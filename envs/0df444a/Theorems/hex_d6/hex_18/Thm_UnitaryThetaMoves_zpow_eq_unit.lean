-- Prove2me | Theorems.hex_d6.hex_18.Thm_UnitaryThetaMoves_zpow_eq_unit
-- name    : UnitaryThetaMoves.zpow_eq_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:10:27.696374+00:00
-- url     : https://prove2.me/theorems/d61869e7-53e2-5a3b-ae7d-eec5eb7f804e
-- title:
--   Unitary Theta Moves: zpow eq unit
-- statement:
--   The Unitary Theta Moves construction uses the zpow eq unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/DeterminantCokernelCount/CokernelIndexFactors/ThirdMomentLaw.lean#L146-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/DeterminantCokernelCount/CokernelIndexFactors/ThirdMomentLaw.lean#L146-L160

import Mathlib
import Definitions.hex_61.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_IdxSmith
import Definitions.hex_40.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_ThirdMomentLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UnitaryThetaMoves
variable {C : Type*} [NormedField C] {Γ : Type*} [CommGroup Γ]
open scoped Matrix

theorem UnitaryThetaMoves.zpow_eq_unit {O K : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] (ϖ : O) (hϖ : Irreducible ϖ) (m : ℤ) (U : Oˣ)
    (h : algebraMap O K ϖ ^ m = algebraMap O K (U : O)) : m = 0 := by sorry
