-- Prove2me | Theorems.hex_d4.hex_55.Thm_GlobalTheory_BigOn_maxSt
-- name    : GlobalTheory.BigOn.maxSt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T21:16:40.397838+00:00
-- url     : https://prove2.me/theorems/d4557da7-479e-5dbc-bc6c-9571a239e8b2
-- title:
--   Big On: max St
-- statement:
--   The Big On construction uses the max St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximumEstimateStatement.lean#L19-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximumEstimateStatement.lean#L19-L30

import Mathlib
import Definitions.hex_f0.hex_a9.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SingleIndexPlacesAreTwisted
import Definitions.hex_d3.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainSup
import Definitions.hex_ef.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondLinkOfWeightRowsStatement
import Definitions.hex_1f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelThetaSeriesSpanOverClassRepresentativesStatement
import Definitions.hex_2e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseThetaKernelSeriesUniqueStatement
import Definitions.hex_7a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximumEstimateStatement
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
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.FWT
open GlobalTheory.BigTop GlobalTheory.BigOn
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BigOn
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.BigOn.maxSt : MaxSt := by sorry
