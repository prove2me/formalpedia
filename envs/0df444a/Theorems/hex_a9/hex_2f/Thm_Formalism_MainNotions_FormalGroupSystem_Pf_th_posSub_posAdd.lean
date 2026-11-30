-- Prove2me | Theorems.hex_a9.hex_2f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_posSub_posAdd
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.th_posSub_posAdd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:27:24.392295+00:00
-- url     : https://prove2.me/theorems/a92fa5dd-1fee-5826-a0d0-1fa4b7d97dd1
-- title:
--   Pf: th pos Sub pos Add
-- statement:
--   The Pf construction uses the th pos Sub pos Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/ThPosSubPosAdd.lean#L87-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/ThPosSubPosAdd.lean#L87-L96

import Definitions.hex_89.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ThRestGcVOf
import Definitions.hex_8d.hex_4a.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TheoremSFromKOneOf
import Definitions.hex_cd.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ThPosSubPosAdd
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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.th_posSub_posAdd {n' : ℕ} (s : Fin n') (d : ℕ) : posSub (posAdd s d) d = s := by sorry
