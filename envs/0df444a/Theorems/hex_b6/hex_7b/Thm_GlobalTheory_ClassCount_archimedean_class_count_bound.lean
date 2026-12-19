-- Prove2me | Theorems.hex_b6.hex_7b.Thm_GlobalTheory_ClassCount_archimedean_class_count_bound
-- name    : GlobalTheory.ClassCount.archimedean_class_count_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:43:31.296817+00:00
-- url     : https://prove2.me/theorems/b67bd1da-4450-50f7-90f6-d44b723f7a80
-- title:
--   Class Count: archimedean class count bound
-- statement:
--   The Class Count construction uses the archimedean class count bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/ArchimedeanClassCountBound.lean#L12-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/ArchimedeanClassCountBound.lean#L12-L120

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_68.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteClassBound
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_a2.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteClassBoundStatement
import Definitions.hex_38.hex_1a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ArchimedeanClassCountBound
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.TestLat GlobalTheory.SumSize GlobalTheory.RowClaim
open GlobalTheory GlobalTheory.ClassCount
set_option maxHeartbeats 2000000

theorem GlobalTheory.ClassCount.archimedean_class_count_bound : _root_.GlobalTheory.FunPr.ThetaLocalInputs → InfClassK := by sorry
