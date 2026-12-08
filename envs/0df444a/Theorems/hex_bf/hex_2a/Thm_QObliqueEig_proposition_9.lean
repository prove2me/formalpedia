-- Prove2me | Theorems.hex_bf.hex_2a.Thm_QObliqueEig_proposition_9
-- name    : QObliqueEig.proposition_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:05.144977+00:00
-- url     : https://prove2.me/theorems/bf2a8689-c8fe-5d6d-87c8-c07e5eb7ac7c
-- title:
--   Proposition 9 — standard block encoding of the oblique eigenprojection with O(α_A α_res log(1/ε)) queries, and α_res = O(c‖Π_in‖/δ) (corrected: Π_in ≠ 0 in the α_res bounds)
-- statement:
--   (i) There is an absolute constant $C>0$ such that for every dimension $N$, oracle ancilla register and known bounds $\alpha_A>0$, $r>0$ (an upper bound on $\alpha_{\rm res}=\max_\theta\|(I-e^{-i\theta}A)^{-1}\|$) and $\varepsilon>0$, a fixed query algorithm with at most $C\,\alpha_A r\log(2+1/\varepsilon)$ queries (62) and normalization factor at most $Cr$ block encodes, with accuracy $\varepsilon$, the Riesz projector $\Pi_{\rm in}$ (37) of every $A$ with no eigenvalue on the unit circle and $\alpha_{\rm res}\le r$, from every exact block encoding of $A/\alpha_A$.
--   (ii) There is an absolute constant $C>0$ such that for every $A$ with no eigenvalue on the unit circle and $\Pi_{\rm in}\ne0$: $\alpha_{\rm res}\le Cc\|\Pi_{\rm in}\|/\delta$ under spectral sets with gap (51); $\alpha_{\rm res}\le C\|\Pi_{\rm in}\|/\delta_{\rm num}$ under (47); $\alpha_{\rm res}\le C\kappa_V\|\Pi_{\rm in}\|/\delta_{\rm eig}$ under (48).
--
--   Differences from the source:
--   - reading: "Π_in can be block encoded" block encodes the target with the stated normalization and O(·) queries → there is an absolute constant C > 0, quantified before the dimension N, the oracle ancilla register and every bound, such that for all known bounds there EXISTS a fixed QueryAlg (its workspace and unitaries depend only on N, the oracle ancilla and the bounds, never on the input matrix or the oracle) whose query count is at most C × the printed cost and whose normalization factor is at most C × the printed normalization, and which block encodes the target for every admissible input matrix and every exact block encoding of it; reason: complexity convention on p. 20 ("the parameters are known bounds … the algorithms use these bounds to choose their internal parameters"); the specific circuit is the proof witness, since its inversion step (Lemma 4, quoted from [14, 28]) is itself existential; quantifying C first keeps O(·) uniform
--   - reading: normalization O(α_res) and O(α_A α_res log 1/ε) queries → a known upper bound r ≥ α_res in place of α_res; reason: p. 20 known-bounds convention
--   - reading: log x (and polylog x) in the query counts → Real.log (2 + x) (polylog x := (Real.log (2 + x))^k with an absolute exponent k quantified with C); reason: keeps every bound positive for all ε > 0 and all parameter values; the same asymptotics as ε → 0
--   - encoding: queries to the block encoding → query gates between fixed unitaries, each the oracle or its adjoint, controlled on chosen workspace basis states (QueryAlg.run); the query count is the number of query gates; reason: Lemma 5 (p. 21) uses the controlled block encoding and its inverse; an uncontrolled query is the case ctrl ≡ true
--   - encoding: block encoding of X/α with normalization factor α and accuracy ε → IsBlockEnc / QueryAlg.Encodes: ‖α (⟨0|⊗I)U(|0⟩⊗I) − X‖ ≤ ε in spectral norm; the input oracle is exact (ε = 0); reason: definition on pp. 5–6 and 20
--   - reading: A has no eigenvalue on the unit circle (standing in Appendices A.2 and B) → hypothesis NoUnitEig A; reason: needed for Π_in (37), the resolvents and S_m to be defined; it is the standing assumption of the sections
--   - correction: no condition on Π_in → Π_in ≠ 0 (Spec_in(A) ≠ ∅); reason: the proof uses ‖Π_out‖ = ‖Π_in‖ (Lemma 8), which needs Π_in ≠ 0; counterexample to the printed claim: N = 1, A = (2): Π_in = 0 while α_res = 1, so no bound C·c·‖Π_in‖/δ = 0 holds (with c = 1, δ = δ_num = 1/2, κ_V = 1, δ_eig = 1) — part (ii) restates Proposition 7; excluded case: A has no eigenvalue inside the unit disk (Π_in = 0)
--   - encoding: α_res = max_{θ∈[0,2π)} ‖(I − e^{−iθ}A)⁻¹‖ ≤ B → ∀ θ : ℝ, ‖(I − e^{−iθ}A)⁻¹‖ ≤ B; reason: same statement (2π-periodic)
--   - encoding: spectra, numerical ranges and spectral sets of a compression A_in = AΠ_in (A_out, A_out⁻¹) → the same notions for the restriction of A to H_in = Im Π_in (H_out = Im(I − Π_in)) with the inherited inner product (inRestr, outRestr, outRestrInv = Ring.inverse of the restriction); reason: the convention stated on p. 22 after (51); the restriction to H_out is invertible, so Ring.inverse is the inverse
--   - encoding: Definition 1 requires c ≥ 1 of a spectral set → IsSpectralSet omits c ≥ 1, and the theorem assumes 1 ≤ c; reason: same instances
--   - encoding: κ_V = max(‖V_in‖‖V_in⁻¹‖, ‖V_out‖‖V_out⁻¹‖) and δ_eig = min_λ ||λ| − 1| (48) → BlocksDiag A Π κ (eigenbasis matrices V_in, V_out with both condition numbers ≤ κ) and EigGapLB A δe (0 < δe ≤ ||λ| − 1| for every eigenvalue); reason: taking κ := κ_V and δe := δ_eig gives the source; for algorithms these are the known bounds of p. 20
-- source:
--   arXiv:2609.40254v1, Proposition 9, p. 24

import Mathlib
import Definitions.hex_78.hex_9d.Def_QObliqueEig_Core
import Definitions.hex_2c.hex_83.Def_QObliqueEig_QueryModel

set_option autoImplicit false

open scoped Matrix

namespace QObliqueEig

/-- **Proposition 9** (Standard block encoding of the oblique eigenprojection;
arXiv:2609.40254v1, p. 24), corrected: the bounds on `α_res` are stated for `Π_in ≠ 0`.
(i) Known-bounds algorithm reading (p. 20): there is an absolute `C > 0` such that for every `N`,
oracle ancilla register and known bounds `α_A > 0`, `r > 0` (an upper bound on
`α_res = max_θ ‖(I − e^{−iθ}A)⁻¹‖`) and `ε > 0`, a fixed algorithm with at most
`C α_A r log(2 + 1/ε)` queries (62) block encodes the Riesz projector `Π_in` (37) of every `A` with no
eigenvalue on the unit circle and `α_res ≤ r`, from every exact block encoding of `A/α_A`, with
normalization factor `≤ C r` and accuracy `ε`.
(ii) There is an absolute `C > 0` such that, for `A` with no eigenvalue on the unit circle and
`Π_in ≠ 0`: `α_res ≤ C c‖Π_in‖/δ` under spectral sets with gap (51); `α_res ≤ C‖Π_in‖/δ_num` under (47);
`α_res ≤ C κ_V‖Π_in‖/δ_eig` under (48). -/
theorem proposition_9 :
    (∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ) (Anc : Type) [Fintype Anc] [DecidableEq Anc] (a₀ : Anc) (αA r ε : ℝ), 0 < αA → 0 < r → 0 < ε →
        ∃ (alg : QueryAlg Anc (Fin N) 1) (αout : ℝ),
          (alg.q : ℝ) ≤ C * (αA * r * Real.log (2 + 1 / ε)) ∧
          αout ≤ C * r ∧
          ∀ A : Matrix (Fin N) (Fin N) ℂ, NoUnitEig A → (∀ θ : ℝ, specNorm ((1 - Complex.exp (-((θ : ℂ) * Complex.I)) • A)⁻¹) ≤ r) →
            ∀ O : Matrix (Anc × Fin N) (Anc × Fin N) ℂ, IsBlockEnc O a₀ αA 0 A →
              alg.Encodes (fun _ => O) a₀ id αout ε (rieszCircle A)) ∧
    (∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ), NoUnitEig A → rieszCircle A ≠ 0 →
        (∀ c δ : ℝ, 1 ≤ c → 0 < δ → δ < 1 → HasSpectralSetsGap A (rieszCircle A) c δ →
          ∀ θ : ℝ, specNorm ((1 - Complex.exp (-((θ : ℂ) * Complex.I)) • A)⁻¹) ≤ C * (c * specNorm (rieszCircle A) / δ)) ∧
        (∀ δn : ℝ, 0 < δn → δn < 1 → NumRangeGap A (rieszCircle A) δn →
          ∀ θ : ℝ, specNorm ((1 - Complex.exp (-((θ : ℂ) * Complex.I)) • A)⁻¹) ≤ C * (specNorm (rieszCircle A) / δn)) ∧
        (∀ κ δe : ℝ, 0 < δe → BlocksDiag A (rieszCircle A) κ → EigGapLB A δe →
          ∀ θ : ℝ, specNorm ((1 - Complex.exp (-((θ : ℂ) * Complex.I)) • A)⁻¹) ≤ C * (κ * specNorm (rieszCircle A) / δe))) := by sorry

end QObliqueEig
