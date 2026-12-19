-- Prove2me | Theorems.hex_d4.hex_5d.Thm_GlobalTheory_RowClaim_rowSum_of_hypotheses_alt
-- name    : GlobalTheory.RowClaim.rowSum_of_hypotheses_alt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:39:01.968177+00:00
-- url     : https://prove2.me/theorems/d45d1ada-dcf3-54e4-8df9-455ec02f6787
-- title:
--   Row Claim: row Sum of hypotheses alt
-- statement:
--   The Row Claim construction uses the row Sum of hypotheses alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/RowSumOfHyp.lean#L12-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/RowSumOfHyp.lean#L12-L32

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_5b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSumOfHyp
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_00.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSumOfPublishedInputsStatement
import Definitions.hex_5f.hex_83.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_RowSumOfHyp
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
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest Formalism.IndefR.WeilFull
open GlobalTheory GlobalTheory.RowClaim
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.RowClaim.rowSum_of_hypotheses_alt : _root_.GlobalTheory.FunPr.ThetaLocalInputs → SumOKK := by sorry
