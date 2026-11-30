-- Prove2me | Theorems.hex_90.hex_75.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_alternate_expansion_of_relations
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.alternate_expansion_of_relations
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:21:49.362148+00:00
-- url     : https://prove2.me/theorems/9075130c-d8fc-59f3-a905-3053380f478e
-- title:
--   Pf: alternate expansion of relations
-- statement:
--   The Pf construction uses the alternate expansion of relations property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/HeckeValueEstimateOfRecordValue.lean#L284-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/HeckeValueEstimateOfRecordValue.lean#L284-L293

import Definitions.hex_35.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TminusLinApply
import Definitions.hex_4d.hex_78.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TheoremCIiiMulti
import Definitions.hex_bf.hex_eb.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HeckeValueEstimateOfRecordValue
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
variable {p : ℕ} [Fact p.Prime] (X : Sys p)

theorem Formalism.MainNotions.FormalGroupSystem.Pf.alternate_expansion_of_relations (D : Formalism.BasicNotions.D7) (hH : RestHecke X) (hT : RestTmFQ X) (h3b : adm3b D X) (h3 : PointsLemma D X)
    (h2b : MassRatio₂ D X) : KernelCommutationUpToUnits D X := by sorry
