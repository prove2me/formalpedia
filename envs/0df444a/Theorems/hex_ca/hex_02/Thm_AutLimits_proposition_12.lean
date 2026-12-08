-- Prove2me | Theorems.hex_ca.hex_02.Thm_AutLimits_proposition_12
-- name    : AutLimits.proposition_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:40:59.143007+00:00
-- url     : https://prove2.me/theorems/ca02fade-7d42-558c-9630-565576fa30b9
-- title:
--   Proposition 12 (p. 65) — Large irreducible maximal subgroups of binary orthogonal groups are smaller than Siegel parabolic
-- statement:
--   **Proposition 12** (arXiv:2609.19250v1, p. 65). For every k ≥ 4 and ε ∈ {+,−}: (1) every large maximal subgroup K < Ω^ε(2k,F2) of Ω^ε(2k,F2) that is irreducible on F2^{2k} has |K| < |P(2k,F2)|; (2) every large maximal subgroup K′ < O^ε(2k,F2) of O^ε(2k,F2) that is irreducible on F2^{2k} and does not contain Ω^ε(2k,F2) has |K′| < |P(2k,F2)|.
--
--   Conventions: binary symplectic model of Clifford-level logical groups ($\mathrm{PCl}_k\cong\mathrm{Sp}(2k,\mathbb F_2)$, $(x\,|\,z)$ order, $P(2k,\mathbb F_2)=P_z$, $U(2k,\mathbb F_2)=U_z$, $\mathrm{GL}(k,\mathbb F_2)=\{\mathrm{diag}(A,A^{-\top})\}$); every code has $n\ge k\ge1$.
--
--   Differences from the source:
--   - encoding: K < Ω_ε(2k,F₂) a large maximal subgroup of Ω_ε (resp. of O_ε) → IsMaximalIn K (OmegaPlus k) ∧ IsLargeIn K (OmegaPlus k), etc., for both signs; reason: Definition 42 relative to the ambient group
-- source:
--   Koh, Majidy, Chakraborty, Gong, Tan, Yao, arXiv:2609.19250v1, Proposition 12, p. 65

import Mathlib
import Definitions.hex_6b.hex_e6.Def_AutLimits_Aschbacher

set_option autoImplicit false

open Matrix Pointwise

namespace AutLimits

/-- **Proposition 12** (large irreducible maximal subgroups of binary orthogonal groups are smaller
than the Siegel parabolic; arXiv:2609.19250v1, p. 65). Let `k ≥ 4` and `ε ∈ {+, -}`.
1. If `K < Ω_ε(2k, F₂)` is a large maximal subgroup of `Ω_ε(2k, F₂)` that is irreducible on
   `V = F₂^{2k}`, then `|K| < |P(2k, F₂)|`.
2. If `K' < O_ε(2k, F₂)` is a large maximal subgroup of `O_ε(2k, F₂)` that is irreducible on `V`
   and does not contain `Ω_ε(2k, F₂)`, then `|K'| < |P(2k, F₂)|`. -/
theorem proposition_12 (k : ℕ) (hk : 4 ≤ k) :
    (∀ K : Subgroup (Sp (Fin k)), IsMaximalIn K (OmegaPlus k) → IsLargeIn K (OmegaPlus k) →
      ¬ IsReducible K → Nat.card K < Nat.card (P (Fin k))) ∧
    (∀ K : Subgroup (Sp (Fin k)), IsMaximalIn K (OmegaMinus k) → IsLargeIn K (OmegaMinus k) →
      ¬ IsReducible K → Nat.card K < Nat.card (P (Fin k))) ∧
    (∀ K : Subgroup (Sp (Fin k)), IsMaximalIn K (Oplus k) → IsLargeIn K (Oplus k) →
      ¬ IsReducible K → ¬ OmegaPlus k ≤ K → Nat.card K < Nat.card (P (Fin k))) ∧
    (∀ K : Subgroup (Sp (Fin k)), IsMaximalIn K (Ominus k) → IsLargeIn K (Ominus k) →
      ¬ IsReducible K → ¬ OmegaMinus k ≤ K → Nat.card K < Nat.card (P (Fin k))) := by sorry

end AutLimits
