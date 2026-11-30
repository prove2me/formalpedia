-- Prove2me | Theorems.hex_78.hex_05.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_cg_of_eq
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.cg_of_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:10:41.338539+00:00
-- url     : https://prove2.me/theorems/7805fa58-f163-4886-900a-e4481118e82b
-- title:
--   Pf: cg of eq
-- statement:
--   The Pf construction uses the cg of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/ThPosSubPosAdd.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/ThPosSubPosAdd.lean#L21-L21

import Definitions.hex_89.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ThRestGcVOf
import Definitions.hex_8d.hex_4a.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TheoremSFromKOneOf
import Definitions.hex_cd.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ThPosSubPosAdd
import Theorems.hex_71.hex_63.Thm_Formalism_InvariantFactorPaths_G7_TwoS_cg_of_eq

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
open Formalism.InvariantFactorPaths.G7 (lamF altF)
variable {ι K : Type} [Field K] (R : Subring K) (pp : K)
variable {R pp}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.cg_of_eq {f g : MvPowerSeries ι K} (h : f = g) : Cg R pp f g := by sorry
