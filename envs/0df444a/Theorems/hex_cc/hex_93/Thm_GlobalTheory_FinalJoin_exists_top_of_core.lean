-- Prove2me | Theorems.hex_cc.hex_93.Thm_GlobalTheory_FinalJoin_exists_top_of_core
-- name    : GlobalTheory.FinalJoin.exists_top_of_core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:09:11.249702+00:00
-- url     : https://prove2.me/theorems/cc9319ba-ed04-5d05-9d6d-446e208167d6
-- title:
--   Final Join: exists top of core
-- statement:
--   The Final Join construction uses the exists top of core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsTopOfCore.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsTopOfCore.lean#L28-L32

import Mathlib
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_9a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCompletionOfCoreSatisfyingLaws
import Definitions.hex_c9.hex_22.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemPerGrpOfIntegral
import Definitions.hex_0c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_HarmonicGermValueChartIndependent
import Definitions.hex_7c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThInCuspCusp
import Definitions.hex_13.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsTopOfCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.FinalJoin GlobalTheory.CompRat
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinalJoin

theorem GlobalTheory.FinalJoin.exists_top_of_core : ∀ (D : D7) (C : Core D), LawsCore C → (∀ j, 1 ≤ (C.Q.Dw j).p + (C.Q.Dw j).q) → OKPsi D → ∃ T : Top D, LawsP T ∧ T.toCore = C := by sorry
