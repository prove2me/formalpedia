-- Prove2me | Theorems.hex_54.hex_da.Thm_QObliqueEig_corollary_19
-- name    : QObliqueEig.corollary_19
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:29.298629+00:00
-- url     : https://prove2.me/theorems/54dab992-c3aa-5652-a18b-6854a17ab93a
-- title:
--   Corollary 19 — the Sylvester solution X is the top-right block of the right-half-plane projector of [[A, C],[0, −B]] and can be block encoded with Õ(cα_K‖Π_in‖/δ) queries
-- statement:
--   (a) For $A,B,C\in\mathbb C^{N\times N}$ with $\mathrm{Spec}(A)$ in the open right half-plane and $\mathrm{Spec}(-B)$ in the open left half-plane, the Sylvester equation $AX+XB=C$ has a unique solution $X$, and the projector onto the right-half-plane invariant subspace of $K=\begin{bmatrix}A&C\\0&-B\end{bmatrix}$ is $\Pi_{\rm in}=\begin{bmatrix}I&X\\0&0\end{bmatrix}$.
--   (b) There are absolute constants $C_0>0$, $k\in\mathbb N$ such that for every $N$, oracle ancilla register and known bounds $\alpha_K>0$, $c\ge1$, $\delta>0$, $\beta>0$, $\varepsilon>0$, a fixed query algorithm with at most $C_0\frac{c\alpha_K\beta}{\delta}\log^k(2+\frac{c\alpha_K\beta}{\delta\varepsilon})$ queries (119) and normalization factor $\alpha_X\le C_0c\beta$ (118) block encodes the solution $X$ with accuracy $\varepsilon$, from every exact block encoding of $K/\alpha_K$, for every such $A,B,C$ with $\|\Pi_{\rm in}\|\le\beta$ whose compressions $K_{\rm in}$, $K_{\rm out}$ admit spectral sets with constant $c$ satisfying (107) with $\alpha_K$.
--
--   Differences from the source:
--   - reading: "Let Π_in = [[I, X],[0, 0]] be the projector onto the right-half-plane invariant subspace of K" → conjunct (a): unique solvability of AX + XB = C and Π_in = fromBlocks 1 X 0 0; reason: an assertion of the corollary, derived in Section 5.3 and Appendix D.3; stated rather than assumed
--   - reading: "the solution X can be block encoded" block encodes the target with the stated normalization and O(·) queries → there is an absolute constant C > 0, quantified before the dimension N, the oracle ancilla register and every bound, such that for all known bounds there EXISTS a fixed QueryAlg (its workspace and unitaries depend only on N, the oracle ancilla and the bounds, never on the input matrix or the oracle) whose query count is at most C × the printed cost and whose normalization factor is at most C × the printed normalization, and which block encodes the target for every admissible input matrix and every exact block encoding of it; reason: complexity convention on p. 20 ("the parameters are known bounds … the algorithms use these bounds to choose their internal parameters"); the specific circuit is the proof witness, since its inversion step (Lemma 4, quoted from [14, 28]) is itself existential; quantifying C first keeps O(·) uniform
--   - reading: ‖Π_in‖, α_A, c, δ (and κ_V in clause 2) → known bounds: β ≥ ‖Π_in‖ replaces ‖Π_in‖ in the costs, and the cost/normalization parameters are the given bounds; reason: p. 20: "the stated costs hold with the bounds in place of the exact values"
--   - reading: log x (and polylog x) in the query counts → Real.log (2 + x) (polylog x := (Real.log (2 + x))^k with an absolute exponent k quantified with C); reason: keeps every bound positive for all ε > 0 and all parameter values; the same asymptotics as ε → 0
--   - encoding: queries to the block encoding → query gates between fixed unitaries, each the oracle or its adjoint, controlled on chosen workspace basis states (QueryAlg.run); the query count is the number of query gates; reason: Lemma 5 (p. 21) uses the controlled block encoding and its inverse; an uncontrolled query is the case ctrl ≡ true
--   - encoding: block encoding of X/α with normalization factor α and accuracy ε → IsBlockEnc / QueryAlg.Encodes: ‖α (⟨0|⊗I)U(|0⟩⊗I) − X‖ ≤ ε in spectral norm; the input oracle is exact (ε = 0); reason: definition on pp. 5–6 and 20
--   - encoding: spectra, numerical ranges and spectral sets of a compression A_in = AΠ_in (A_out, A_out⁻¹) → the same notions for the restriction of A to H_in = Im Π_in (H_out = Im(I − Π_in)) with the inherited inner product (inRestr, outRestr, outRestrInv = Ring.inverse of the restriction); reason: the convention stated on p. 22 after (51); the restriction to H_out is invertible, so Ring.inverse is the inverse
--   - encoding: Definition 1 requires c ≥ 1 of a spectral set → IsSpectralSet omits c ≥ 1, and the theorem assumes 1 ≤ c; reason: same instances
--   - encoding: g(B) for g analytic on a neighbourhood of K → holomorphic functional calculus by Hermite interpolation (holCalc/matFun/endFun); reason: for g analytic on an open set containing the spectrum this is the Riesz–Dunford value g(B) of p. 11 and p. 31
--   - encoding: projector onto the right-half-plane invariant subspace → spectralProj K rhp; reason: by Lemma 1
--   - encoding: block encoding of the N × N matrix X → the output block read on the first N system coordinates (Sum.inl) of the 2N-dimensional system; reason: a fixed permutation moves the top-right block there
-- source:
--   arXiv:2609.40254v1, Corollary 19, p. 37

import Mathlib
import Definitions.hex_78.hex_9d.Def_QObliqueEig_Core
import Definitions.hex_2c.hex_83.Def_QObliqueEig_QueryModel

set_option autoImplicit false

open scoped Matrix

namespace QObliqueEig

/-- **Corollary 19** (Sylvester equation; arXiv:2609.40254v1, p. 37).
(a) For `A, B, C ∈ ℂ^{N×N}` with `Spec(A)` in the open right half-plane and `Spec(−B)` in the open
left half-plane, the Sylvester equation `AX + XB = C` has a unique solution `X`, and the projector
onto the right-half-plane invariant subspace of `K = [[A, C], [0, −B]]` is `Π_in = [[I, X], [0, 0]]`.
(b) Known-bounds algorithm reading (p. 20): there are absolute constants `C₀ > 0`, `k ∈ ℕ` such that
for every `N`, oracle ancilla register and known bounds `α_K > 0`, `c ≥ 1`, `δ > 0`, `β ≥ ‖Π_in‖`,
`ε > 0`, a fixed algorithm with at most `C₀ (c α_K β/δ) log^k(2 + c α_K β/(δε))` queries (119) and
normalization factor `α_X ≤ C₀ cβ` (118) block encodes the solution `X` with accuracy `ε` (output block
read on the first `N` system coordinates), from every exact block encoding of `K/α_K`, whenever the
compressions `K_in`, `K_out` admit spectral sets with constant `c` satisfying (107) with `α_K`. -/
theorem corollary_19 :
    (∀ (N : ℕ) (A B Cm : Matrix (Fin N) (Fin N) ℂ), (∀ μ ∈ spectrum ℂ A, 0 < μ.re) →
      (∀ μ ∈ spectrum ℂ (-B), μ.re < 0) →
      (∃! X : Matrix (Fin N) (Fin N) ℂ, A * X + X * B = Cm) ∧
      ∀ X : Matrix (Fin N) (Fin N) ℂ, A * X + X * B = Cm →
        spectralProj (sylvesterAug A B Cm) rhp = Matrix.fromBlocks 1 X 0 0) ∧
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ k : ℕ,
      ∀ (N : ℕ) (Anc : Type) [Fintype Anc] [DecidableEq Anc] (a₀ : Anc) (αK c δ β ε : ℝ),
        0 < αK → 1 ≤ c → 0 < δ → 0 < β → 0 < ε →
        ∃ (alg : QueryAlg Anc (Fin N ⊕ Fin N) 1) (αout : ℝ),
          (alg.q : ℝ) ≤ C₀ * ((c * αK * β / δ) * Real.log (2 + c * αK * β / (δ * ε)) ^ k) ∧
          αout ≤ C₀ * (c * β) ∧
          ∀ A B Cm : Matrix (Fin N) (Fin N) ℂ, (∀ μ ∈ spectrum ℂ A, 0 < μ.re) →
            (∀ μ ∈ spectrum ℂ (-B), μ.re < 0) →
            specNorm (spectralProj (sylvesterAug A B Cm) rhp) ≤ β →
            (∃ Kin Kout : Set ℂ, HasSpectralSets (sylvesterAug A B Cm) (spectralProj (sylvesterAug A B Cm) rhp) Kin Kout c ∧
              HalfPlaneSets Kin Kout δ αK) →
            ∀ O : Matrix (Anc × (Fin N ⊕ Fin N)) (Anc × (Fin N ⊕ Fin N)) ℂ,
              IsBlockEnc O a₀ αK 0 (sylvesterAug A B Cm) →
              ∀ X : Matrix (Fin N) (Fin N) ℂ, A * X + X * B = Cm →
                alg.Encodes (fun _ => O) a₀ Sum.inl αout ε X := by sorry

end QObliqueEig
