-- Prove2me | Theorems.hex_b8.hex_78.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_norm_le_one_iff
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.sx_norm_le_one_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:27:28.189481+00:00
-- url     : https://prove2.me/theorems/b878b3ef-aba4-5e1b-9f0b-60e729f851be
-- title:
--   Pf: sx norm le one iff
-- statement:
--   The Pf construction uses the sx norm le one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/PositivityConditionHolds.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/PositivityConditionHolds.lean#L21-L23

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.sx_norm_le_one_iff (x : K0 p) : ‖x‖ ≤ 1 ↔ ∃ w : WW p, algebraMap (WW p) (K0 p) w = x := by sorry
