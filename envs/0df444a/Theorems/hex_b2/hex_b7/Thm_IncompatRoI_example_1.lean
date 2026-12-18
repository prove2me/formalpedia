-- Prove2me | Theorems.hex_b2.hex_b7.Thm_IncompatRoI_example_1
-- name    : IncompatRoI.example_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:41.125502+00:00
-- url     : https://prove2.me/theorems/b2b72e49-4eee-542e-95f2-a20a64cb7ebb
-- title:
--   Example 1 — $Z(\eta)$: $I=\eta$, HM $=\eta^2/16<2(\sqrt{1+\eta}-1)^2$, $R(\mathrm{id},Z(\eta))=(\sqrt{1+\eta}-1)^2$
-- statement:
--   Let $\eta\in[0,1]$ and let $Z(\eta)^{\pm1}=\frac12(1\pm\eta\sigma_z)$ be the unbiased binary qubit POVM (Eq. (12)). Then:
--   1. $\|Z(\eta)^{\pm1}\|=\frac{1+\eta}2$;
--   2. $I(Z(\eta))=\eta$;
--   3. the Heinosaari–Miyadera expression of $Z(\eta)$ equals $\eta^2/16$, and for $\eta\in(0,1]$ it is strictly smaller than the robustness-based bound: $\eta^2/16<2(\sqrt{1+\eta}-1)^2$;
--   4. $R(\mathrm{id}_A,Z(\eta))=(\sqrt{1+\eta}-1)^2$, so Eq. (7) holds with equality ($d=2$).
--
--   The example shows that Proposition 4 is tight and that Corollary 1 improves the HM bound for this family.
--
--   Differences from the source:
--   - encoding: R and I defined as a minimum → the real `sInf` of the same feasible set; reason: the feasible sets are nonempty and bounded below by 0, so `sInf` is the minimum value; attainment is not asserted
--   - reading: "Our bound outperforms the HM bound for all η ∈ (0, 1]" → η²/16 < 2(√(1+η) − 1)² for 0 < η; reason: the comparison of the two closed-form bounds made in the text and Fig. 2
--   - encoding: outcomes j = ±1 → index 0 for +1 and 1 for −1; reason: relabelling of a two-element outcome set
-- source:
--   arXiv:2605.11924v3, Example 1, p. 9

import Mathlib
import Definitions.hex_3e.hex_1d.Def_IncompatRoI_Robustness
import Definitions.hex_c2.hex_46.Def_IncompatRoI_Examples

open scoped Matrix ComplexOrder

namespace IncompatRoI

/-- arXiv:2605.11924v3, **Example 1**, p. 9 (with App. F.3, pp. 31-32). For `η ∈ [0, 1]` and the
qubit POVM `Z(η)^{±1} = ½(1 ± η σ_z)`: `‖Z(η)^{±1}‖ = (1 + η)/2`; `I(Z(η)) = η`; the HM expression
equals `η²/16`, which is strictly below `2(√(1 + η) - 1)²` for `η ∈ (0, 1]`; and
`R(id_A, Z(η)) = (√(1 + η) - 1)²`, the equality case of Eq. (7) (`d = 2`). -/
theorem example_1 (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    (∀ j, opNorm (zPOVM η j) = (1 + η) / 2) ∧
      robMeas (zPOVM η) = η ∧
      hmBound (zPOVM η) = η ^ 2 / 16 ∧
      (0 < η → η ^ 2 / 16 < 2 * (Real.sqrt (1 + η) - 1) ^ 2) ∧
      RoIChannelPOVM (LinearMap.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
          (zPOVM η) = (Real.sqrt (1 + η) - 1) ^ 2 := by sorry

end IncompatRoI
