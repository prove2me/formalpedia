-- Prove2me | Theorems.hex_83.hex_61.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_div_p_iff
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.sx_div_p_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:26:36.13422+00:00
-- url     : https://prove2.me/theorems/8361c31e-2654-5dea-a0b9-0119373ef6ca
-- title:
--   Pf: sx div p iff
-- statement:
--   The Pf construction uses the sx div p iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/PositivityConditionHolds.lean#L93-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/PositivityConditionHolds.lean#L93-L105

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_95.hex_cd.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_WModel
import Definitions.hex_b3.hex_c7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_LocalComponentGL
import Definitions.hex_da.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PositivityConditionHolds
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_86.hex_ed.Thm_Formalism_InvariantFactorPaths_G7_WModel_abv_le_one_iff
import Theorems.hex_7c.hex_2d.Thm_Formalism_InvariantFactorPaths_G7_WModel_abv_le_pow_iff
import Theorems.hex_11.hex_4a.Thm_Formalism_InvariantFactorPaths_G7_WModel_norm_def

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (WModel.nf WModel.norm_def WModel.abv_le_one_iff WModel.abv_le_pow_iff)
attribute [local instance] Formalism.InvariantFactorPaths.G7.WModel.nf
variable (p : ℕ) [hp : Fact p.Prime]
attribute [local instance] sx_charZero

theorem Formalism.MainNotions.FormalGroupSystem.Pf.sx_div_p_iff {ι : Type} (f : MvPowerSeries ι (K0 p)) :
    (∀ n, ‖MvPowerSeries.coeff n f‖ ≤ (p : ℝ)⁻¹) ↔
      ∃ Q : MvPowerSeries ι (WW p), f = (p : K0 p) • MvPowerSeries.map (algebraMap (WW p) (K0 p)) Q := by sorry
