-- Prove2me | Theorems.hex_bc.hex_ad.Thm_KStar_Consta_exists_quadField
-- name    : KStar.Consta.exists_quadField
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:01:29.396842+00:00
-- url     : https://prove2.me/theorems/bcad774d-c382-5357-8e4e-304fbdcdc6f7
-- title:
--   Consta: exists quad Field
-- statement:
--   The Consta construction uses the exists quad Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/ExplicitConstants/SplitCharY.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/ExplicitConstants/SplitCharY.lean#L11-L21

import Definitions.hex_9f.hex_f8.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_ExplicitConstants_RootDiscriminantPowerBounds
import Definitions.hex_f3.hex_02.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_QuadraticCharacterLegendreSymbol
import Definitions.hex_1b.hex_86.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_ExistsHostDataWild
import Definitions.hex_52.hex_b7.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_ExistsIsPrimitiveRootIff
import Definitions.hex_90.hex_b1.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_CondDvd
import Definitions.hex_dc.hex_8a.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_ExplicitConstants_SplitCharY
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField KStar.Ram
open KStar KStar.Consta

theorem KStar.Consta.exists_quadField {d : ℕ} (hd : d.Prime) (h4 : d % 4 = 3) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Module.finrank ℚ K = 2 ∧ discr K = -(d : ℤ) := by sorry
