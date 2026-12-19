-- Prove2me | Theorems.hex_86.hex_f0.Thm_GlobalTheory_BigOn_geoSt_of_pageSt
-- name    : GlobalTheory.BigOn.geoSt_of_pageSt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:58:24.597216+00:00
-- url     : https://prove2.me/theorems/86f05745-874f-5292-9836-bafdaeafb426
-- title:
--   Big On: geo St of page St
-- statement:
--   The Big On construction uses the geo St of page St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeometricFromPageEstimate.lean#L36-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeometricFromPageEstimate.lean#L36-L61

import Mathlib
import Definitions.hex_f0.hex_a9.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SingleIndexPlacesAreTwisted
import Definitions.hex_ec.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RunsHoldOfTies
import Definitions.hex_67.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeavesSupSpanData
import Definitions.hex_63.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasIndexBoundOfRuns
import Definitions.hex_3f.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NumOfFjEqOfRecord
import Definitions.hex_6a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeafDepthAllRecord
import Definitions.hex_ef.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondLinkOfWeightRowsStatement
import Definitions.hex_a5.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RunNumericalConditionsHoldAlongFamilyStatement
import Definitions.hex_3f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricFromPageEstimate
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
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.FWT
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BigOn

theorem GlobalTheory.BigOn.geoSt_of_pageSt : PageSt → GeoSt := by sorry
