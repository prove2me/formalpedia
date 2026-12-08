-- Prove2me | Theorems.hex_51.hex_9f.Thm_QObliqueEig_theorem_2
-- name    : QObliqueEig.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:15.443594+00:00
-- url     : https://prove2.me/theorems/519fb614-da52-5191-b96a-fdb134ff6cea
-- title:
--   Theorem 2 — quantum oblique eigenprojection on the unit disk with normalization O(c‖Π_in‖) and Õ(cα_A‖Π_in‖/δ) queries
-- statement:
--   There is an absolute constant $C>0$ with the following property (known-bounds reading of p. 20). For every dimension $N$, every oracle ancilla register and all known bounds $\alpha_A>0$, $c\ge1$, $0<\delta<1$, $\beta>0$ and every $\varepsilon>0$, there is a quantum query algorithm, fixed in advance (independent of the input matrix and of the oracle), with at most $C\,\frac{c\alpha_A\beta}{\delta}\log(2+\frac{c\beta}{\varepsilon})\log(2+\frac1\varepsilon)$ queries (95) to the controlled block encoding and its inverse, and a normalization factor $\alpha_\Pi\le Cc\beta$ (94), such that: for every square matrix $A$ whose spectrum is disjoint from the unit circle, whose Riesz projector (37) satisfies $\|\Pi_{\rm in}\|\le\beta$, and whose compressions $A_{\rm in}$ and $A_{\rm out}^{-1}$ (on $\mathcal H_{\rm in}$, $\mathcal H_{\rm out}$) admit spectral sets with constant $c$ and gap $\delta$ (51), and for every exact block encoding of $A/\alpha_A$, the algorithm block encodes $\Pi_{\rm in}$ with normalization factor $\alpha_\Pi$ and accuracy $\varepsilon$. In particular, the same holds (1) with $c=1+\sqrt2$ and $\delta=\delta_{\rm num}$ under the numerical-range assumption (47), $0<\delta_{\rm num}<1$; (2) with $c=\kappa_V$ and $\delta=\delta_{\rm eig}/2$ under the diagonalizability assumption (48), for known bounds $\kappa_V\ge1$ and $\delta_{\rm eig}>0$.
--
--   Differences from the source:
--   - reading: "the two-sided block preconditioning (87) with t_1 = t_2 = 1/√n and n = Θ((1/δ) log(c‖Π_in‖/ε))" block encodes the target with the stated normalization and O(·) queries → there is an absolute constant C > 0, quantified before the dimension N, the oracle ancilla register and every bound, such that for all known bounds there EXISTS a fixed QueryAlg (its workspace and unitaries depend only on N, the oracle ancilla and the bounds, never on the input matrix or the oracle) whose query count is at most C × the printed cost and whose normalization factor is at most C × the printed normalization, and which block encodes the target for every admissible input matrix and every exact block encoding of it; reason: complexity convention on p. 20 ("the parameters are known bounds … the algorithms use these bounds to choose their internal parameters"); the specific circuit is the proof witness, since its inversion step (Lemma 4, quoted from [14, 28]) is itself existential; quantifying C first keeps O(·) uniform
--   - reading: ‖Π_in‖, α_A, c, δ (and κ_V, δ_eig, δ_num in the clauses) → known bounds: β ≥ ‖Π_in‖ replaces ‖Π_in‖ in the costs, and the cost/normalization parameters are the given bounds; reason: p. 20: "the stated costs hold with the bounds in place of the exact values"
--   - reading: log x (and polylog x) in the query counts → Real.log (2 + x) (polylog x := (Real.log (2 + x))^k with an absolute exponent k quantified with C); reason: keeps every bound positive for all ε > 0 and all parameter values; the same asymptotics as ε → 0
--   - encoding: queries to the block encoding → query gates between fixed unitaries, each the oracle or its adjoint, controlled on chosen workspace basis states (QueryAlg.run); the query count is the number of query gates; reason: Lemma 5 (p. 21) uses the controlled block encoding and its inverse; an uncontrolled query is the case ctrl ≡ true
--   - encoding: block encoding of X/α with normalization factor α and accuracy ε → IsBlockEnc / QueryAlg.Encodes: ‖α (⟨0|⊗I)U(|0⟩⊗I) − X‖ ≤ ε in spectral norm; the input oracle is exact (ε = 0); reason: definition on pp. 5–6 and 20
--   - encoding: spectra, numerical ranges and spectral sets of a compression A_in = AΠ_in (A_out, A_out⁻¹) → the same notions for the restriction of A to H_in = Im Π_in (H_out = Im(I − Π_in)) with the inherited inner product (inRestr, outRestr, outRestrInv = Ring.inverse of the restriction); reason: the convention stated on p. 22 after (51); the restriction to H_out is invertible, so Ring.inverse is the inverse
--   - encoding: Definition 1 requires c ≥ 1 of a spectral set → IsSpectralSet omits c ≥ 1, and the theorem assumes 1 ≤ c; reason: same instances
--   - encoding: g(B) for g analytic on a neighbourhood of K → holomorphic functional calculus by Hermite interpolation (holCalc/matFun/endFun); reason: for g analytic on an open set containing the spectrum this is the Riesz–Dunford value g(B) of p. 11 and p. 31
--   - encoding: κ_V = max(‖V_in‖‖V_in⁻¹‖, ‖V_out‖‖V_out⁻¹‖) and δ_eig = min_λ ||λ| − 1| (48) → BlocksDiag A Π κ (eigenbasis matrices V_in, V_out with both condition numbers ≤ κ) and EigGapLB A δe (0 < δe ≤ ||λ| − 1| for every eigenvalue); reason: taking κ := κ_V and δe := δ_eig gives the source; for algorithms these are the known bounds of p. 20
--   - reading: κ_V (no lower bound stated) → known bound κ ≥ 1; reason: κ_V ≥ ‖V V⁻¹‖ = 1 whenever a block is nonzero, which holds for N ≥ 1; excludes no instance with N ≥ 1
--   - reading: clause 2: δ = δ_eig/2 with (51) requiring δ < 1 → no upper bound on δ_eig; reason: δ_eig > 1 forces Spec_in(A) = ∅ (|λ| < 1 gives ||λ| − 1| ≤ 1), a case the statement covers rather than excludes
--   - encoding: no premise on Π_in → no premise Π_in ≠ 0; reason: under the known-bounds reading the case Π_in = 0 is covered (β ≥ ‖Π_in‖)
-- source:
--   arXiv:2609.40254v1, Theorem 2, p. 30

import Mathlib
import Definitions.hex_78.hex_9d.Def_QObliqueEig_Core
import Definitions.hex_2c.hex_83.Def_QObliqueEig_QueryModel

set_option autoImplicit false

open scoped Matrix

namespace QObliqueEig

/-- **Theorem 2** (Quantum oblique eigenprojection on the unit disk; arXiv:2609.40254v1, p. 30),
in the known-bounds algorithm reading (p. 20). There is an absolute constant `C > 0` such that for
every dimension `N`, every oracle ancilla register and all known bounds `α_A > 0`, `c ≥ 1`,
`0 < δ < 1`, `β > 0` (an upper bound on `‖Π_in‖`) and accuracy `ε > 0`, there is a quantum query
algorithm — fixed in advance, independent of `A` and of the oracle — with at most
`C (c α_A β/δ) log(2 + cβ/ε) log(2 + 1/ε)` queries (95) to the (controlled) block encoding and its
inverse, and a normalization factor `α_Π ≤ C cβ` (94), such that for every square matrix `A` with no
eigenvalue on the unit circle, `‖Π_in‖ ≤ β` for its Riesz projector `Π_in` (37), and whose
compressions `A_in`, `A_out⁻¹` (on `H_in`, `H_out`) admit spectral sets with constant `c` and gap `δ`
(51), and for every exact block encoding `O` of `A/α_A`, the algorithm block encodes `Π_in` with
normalization factor `α_Π` and accuracy `ε`. In particular this holds
1. with `c = 1 + √2`, `δ = δ_num` under the numerical-range assumption (47), `0 < δ_num < 1`;
2. with `c = κ_V`, `δ = δ_eig/2` under the diagonalizability assumption (48) (`κ_V ≥ 1` an upper
   bound on the per-block eigenbasis condition number, `0 < δ_eig ≤ min_λ ||λ| − 1|`). -/
theorem theorem_2 :
    ∃ C : ℝ, 0 < C ∧
    (∀ (N : ℕ) (Anc : Type) [Fintype Anc] [DecidableEq Anc] (a₀ : Anc) (αA c δ β ε : ℝ),
      0 < αA → 1 ≤ c → 0 < δ → δ < 1 → 0 < β → 0 < ε →
      ∃ (alg : QueryAlg Anc (Fin N) 1) (αout : ℝ),
        (alg.q : ℝ) ≤ C * (c * αA * β / δ) * Real.log (2 + c * β / ε) * Real.log (2 + 1 / ε) ∧
        αout ≤ C * (c * β) ∧
        ∀ A : Matrix (Fin N) (Fin N) ℂ, NoUnitEig A → specNorm (rieszCircle A) ≤ β →
          HasSpectralSetsGap A (rieszCircle A) c δ →
          ∀ O : Matrix (Anc × Fin N) (Anc × Fin N) ℂ, IsBlockEnc O a₀ αA 0 A →
            alg.Encodes (fun _ => O) a₀ id αout ε (rieszCircle A)) ∧
    (∀ (N : ℕ) (Anc : Type) [Fintype Anc] [DecidableEq Anc] (a₀ : Anc) (αA δn β ε : ℝ),
      0 < αA → 0 < δn → δn < 1 → 0 < β → 0 < ε →
      ∃ (alg : QueryAlg Anc (Fin N) 1) (αout : ℝ),
        (alg.q : ℝ) ≤ C * ((1 + Real.sqrt 2) * αA * β / δn) * Real.log (2 + (1 + Real.sqrt 2) * β / ε) *
          Real.log (2 + 1 / ε) ∧
        αout ≤ C * ((1 + Real.sqrt 2) * β) ∧
        ∀ A : Matrix (Fin N) (Fin N) ℂ, NoUnitEig A → specNorm (rieszCircle A) ≤ β →
          NumRangeGap A (rieszCircle A) δn →
          ∀ O : Matrix (Anc × Fin N) (Anc × Fin N) ℂ, IsBlockEnc O a₀ αA 0 A →
            alg.Encodes (fun _ => O) a₀ id αout ε (rieszCircle A)) ∧
    (∀ (N : ℕ) (Anc : Type) [Fintype Anc] [DecidableEq Anc] (a₀ : Anc) (αA κ δe β ε : ℝ),
      0 < αA → 1 ≤ κ → 0 < δe → 0 < β → 0 < ε →
      ∃ (alg : QueryAlg Anc (Fin N) 1) (αout : ℝ),
        (alg.q : ℝ) ≤ C * (κ * αA * β / (δe / 2)) * Real.log (2 + κ * β / ε) * Real.log (2 + 1 / ε) ∧
        αout ≤ C * (κ * β) ∧
        ∀ A : Matrix (Fin N) (Fin N) ℂ, NoUnitEig A → specNorm (rieszCircle A) ≤ β →
          BlocksDiag A (rieszCircle A) κ → EigGapLB A δe →
          ∀ O : Matrix (Anc × Fin N) (Anc × Fin N) ℂ, IsBlockEnc O a₀ αA 0 A →
            alg.Encodes (fun _ => O) a₀ id αout ε (rieszCircle A)) := by sorry

end QObliqueEig
