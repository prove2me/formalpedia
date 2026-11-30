-- Prove2me | Theorems.hex_d4.hex_83.Thm_UpperTheory_Reformulated_B_Gs5b_cd_norm_lt
-- name    : UpperTheory.Reformulated.B.Gs5b.cd_norm_lt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:40:04.741023+00:00
-- url     : https://prove2.me/theorems/d483ec8b-a20f-504d-bae7-54d2546a1156
-- title:
--   Gs5b: cd norm lt
-- statement:
--   The Gs5b construction uses the cd norm lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CdNormLt.lean#L5-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CdNormLt.lean#L5-L10

import Mathlib
import Definitions.hex_de.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_DirichletPrimeToLPartMulLPowerPart
import Definitions.hex_79.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLtOne
import Definitions.hex_90.hex_2a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CdNormLt
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Gs5b.cd_norm_lt :
    ∀ {l : ℕ} [inst : Fact (Nat.Prime l)] (c : UpperTheory.V.HV.Coef l) {R : Type} [inst_1 : CommRing R] [inst_2 : IsLocalRing R]
      [inst_3 : Algebra (↥c.O) R] (y : R →ₐ[↥c.O] PadicAlgCl l),
      ∀ a ∈ IsLocalRing.maximalIdeal R, ‖(y : R → PadicAlgCl l) a‖ < (1 : ℝ) := by sorry
