-- Prove2me | Theorems.hex_5f.hex_21.Thm_GlobalTheory_FinalJoin_FieldAlg_recordField_le_of_pinField
-- name    : GlobalTheory.FinalJoin.FieldAlg.recordField_le_of_pinField
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:08:29.55011+00:00
-- url     : https://prove2.me/theorems/5f213044-8d0b-534b-abeb-dfa9e8b4db96
-- title:
--   Field Alg: record Field le of pin Field
-- statement:
--   The Field Alg construction uses the record Field le of pin Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/FunctionFieldAlgClosedLevel.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/FunctionFieldAlgClosedLevel.lean#L16-L23

import Mathlib
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_94.hex_55.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeEmbeddingLiftDatumHermitianSpace
import Definitions.hex_07.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDatumRankOne
import Definitions.hex_b5.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CoeffFieldAlgClosedFunctionFieldOfTorsionDefinedStatement
import Definitions.hex_08.hex_af.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmCurveTorsionDefinedOverOfWeberValuesStatement
import Definitions.hex_3e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FunctionFieldAlgClosedLevel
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
open GlobalTheory GlobalTheory.FinalJoin GlobalTheory.FinalJoin.FieldAlg

theorem GlobalTheory.FinalJoin.FieldAlg.recordField_le_of_pinField {D : D7} (Q : Par D) (h : Q.PinField) : FO D ≤ Q.c.F := by sorry
