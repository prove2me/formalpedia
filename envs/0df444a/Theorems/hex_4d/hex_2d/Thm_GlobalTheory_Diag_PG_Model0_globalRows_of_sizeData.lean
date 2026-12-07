-- Prove2me | Theorems.hex_4d.hex_2d.Thm_GlobalTheory_Diag_PG_Model0_globalRows_of_sizeData
-- name    : GlobalTheory.Diag.PG.Model0.globalRows_of_sizeData
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:19:15.035475+00:00
-- url     : https://prove2.me/theorems/4d2d1b0e-ef4c-5169-9dbe-e3f84a611cc0
-- title:
--   Model0: global Rows of size Data
-- statement:
--   The Model0 construction uses the global Rows of size Data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/GlobalRowsOfSizeParameters.lean#L207-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/GlobalRowsOfSizeParameters.lean#L207-L248

import Mathlib
import Definitions.hex_b8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ToGlob0
import Definitions.hex_86.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CosetExpUnique
import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyRecordOfLocStage
import Definitions.hex_5b.hex_58.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRecordOverChoices
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_79.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobalRowsOfSizeParameters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.Model0
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S

theorem GlobalTheory.Diag.PG.Model0.globalRows_of_sizeData {D : D7} (L : SizeData₂ D) (P : ParameterChoice' D L) (Sz : SizesAt L) (h2 : 2 ≤ XX L)
    (h3 : 5 / szTh L ≤ XX L) (CD : ℝ) (h0 : 0 < CD) (hC : CD ≤ P.CCount) :
    Glob0 D L.sc.x L.sc.eps CD (P.CYL + 1) := by sorry
