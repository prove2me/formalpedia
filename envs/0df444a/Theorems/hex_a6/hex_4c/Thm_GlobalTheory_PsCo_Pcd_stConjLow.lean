-- Prove2me | Theorems.hex_a6.hex_4c.Thm_GlobalTheory_PsCo_Pcd_stConjLow
-- name    : GlobalTheory.PsCo.Pcd.stConjLow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:40:57.27148+00:00
-- url     : https://prove2.me/theorems/a64c2cbf-3ce4-5821-b8fe-c5f77bdb474e
-- title:
--   Pcd: st Conj Low
-- statement:
--   The Pcd construction uses the st Conj Low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjTransposeSignFormDiagEqSignedSumCol.lean#L572-L624
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjTransposeSignFormDiagEqSignedSumCol.lean#L572-L624

import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjTransposeSignFormDiagEqSignedSumCol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL (UJ KG toM)
open GlobalTheory.PsCo.Pc1 (rM)
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pcd

theorem GlobalTheory.PsCo.Pcd.stConjLow : GlobalTheory.PsCo.Pc3.StConjLow := by sorry
