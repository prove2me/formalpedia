-- Prove2me | Theorems.hex_d0.hex_f7.Thm_AdvFTQC_Codes_lemma_3_6
-- name    : AdvFTQC.Codes.lemma_3_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T07:25:56.563723+00:00
-- url     : https://prove2.me/theorems/d0f76f6d-7cb3-5463-94f6-ba43aaf72812
-- title:
--   Lemma 3.6 — the dual of a weighted Reed–Solomon code on any $E\subseteq\mathbb F_q$ is weighted Reed–Solomon of complementary dimension
-- statement:
--   Let $F=\mathbb F_q$ be a finite field, $E\subseteq F$ a set of size $n=|E|$, $\ell\le n$ a nonnegative integer, and $\beta\in(F^*)^E$ a vector of nonzero coefficients. Then there exists another vector $\beta'\in(F^*)^E$ such that
--   $$\big(\beta*\mathrm{ev}_E(F[X]^{[0,\ell)})\big)^\perp=\beta'*\mathrm{ev}_E(F[X]^{[0,n-\ell)}).$$
--
--   Differences from the source:
--   - encoding: $E\subseteq\mathbb F_q$, $\beta\in(\mathbb F_q^*)^E$ → `E : Finset F` and `β : E → F` with `∀ x, β x ≠ 0`, where `F` is any finite field; reason: $\mathbb F_q$ is finite, so its subsets are finite sets; same instances.
--   - encoding: the exponent sets $[0,\ell)$ and $[0,n-\ell)$ → the real intervals `Set.Ico 0 ℓ` and `Set.Ico 0 (n - ℓ)`, with $n-\ell$ computed in $\mathbb R$; reason: Definition 3.5 takes exponent sets $M\subseteq\mathbb R^u$, and $n-\ell\ge0$ because $\ell\le n$; same instances.
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Lemma 3.6, p. 21

import Mathlib
import Definitions.hex_63.hex_78.Def_AdvFTQC_Codes_LinearCode
import Definitions.hex_f9.hex_4b.Def_AdvFTQC_Codes_PolyEvaluation

namespace AdvFTQC.Codes

/-- **Lemma 3.6** (arXiv:2608.16857v2, p. 21). For every `E ⊆ F_q`, every nonnegative integer
`ℓ ≤ n := |E|`, and every vector of nonzero coefficients `β ∈ (F_q^*)^E`, there exists another
vector `β' ∈ (F_q^*)^E` such that
`(β ∗ ev_E(F_q[X]^{[0,ℓ)}))^⊥ = β' ∗ ev_E(F_q[X]^{[0,n−ℓ)})`. -/
theorem lemma_3_6 {F : Type*} [Field F] [Fintype F] (E : Finset F) (ℓ : ℕ) (hℓ : ℓ ≤ E.card)
    (β : E → F) (hβ : ∀ x, β x ≠ 0) :
    ∃ β' : E → F, (∀ x, β' x ≠ 0) ∧
      dual (weightCode β ((polySpace1 F (Set.Ico (0 : ℝ) ℓ)).map (evalOn1 F E))) =
        weightCode β'
          ((polySpace1 F (Set.Ico (0 : ℝ) ((E.card : ℝ) - ℓ))).map (evalOn1 F E)) := by sorry

end AdvFTQC.Codes
