-- Prove2me | Theorems.hex_54.hex_33.Thm_GlobalTheory_ClassCount_infClassK
-- name    : GlobalTheory.ClassCount.infClassK
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T06:03:42.230883+00:00
-- url     : https://prove2.me/theorems/54333f94-d32d-5652-add0-9dd62f0c84b7
-- title:
--   Class Count: inf Class K
-- statement:
--   The Class Count construction uses the inf Class K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfiniteClassBound.lean#L24-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfiniteClassBound.lean#L24-L136

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_43.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HBdNonneg
import Definitions.hex_c7.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteVertexClassesCardLePrincipalCongruenceStatement
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTopVertexClassesLeClassNumberBoundNormPowStatement
import Definitions.hex_47.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsNormGridModulusLeExpDepthLogNormSumStatement
import Definitions.hex_f5.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteKernelNodeRankLeTotalRankStatement
import Definitions.hex_fa.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterSizeConditionsNumericBoundsStatement
import Definitions.hex_88.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalCongruenceLeTopLevelClassSumStatement
import Definitions.hex_e5.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSumVertexLevelsContainPrincipalCongruenceStatement
import Definitions.hex_68.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteClassBound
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

theorem GlobalTheory.ClassCount.infClassK : GlobalTheory.FunPr.Hypotheses₂ → InfClassK := by sorry
