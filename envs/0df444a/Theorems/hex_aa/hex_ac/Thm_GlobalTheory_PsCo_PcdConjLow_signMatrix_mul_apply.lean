-- Prove2me | Theorems.hex_aa.hex_ac.Thm_GlobalTheory_PsCo_PcdConjLow_signMatrix_mul_apply
-- name    : GlobalTheory.PsCo.PcdConjLow.signMatrix_mul_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:30:08.187426+00:00
-- url     : https://prove2.me/theorems/aaaccbfc-5185-5758-a6ee-fed77ca38b5b
-- title:
--   Pcd Conj Low: sign Matrix mul apply
-- statement:
--   The Pcd Conj Low construction uses the sign Matrix mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjTransposeSignFormDiagEqSignedSumCol.lean#L206-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjTransposeSignFormDiagEqSignedSumCol.lean#L206-L208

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
open Formalism.REAL (UJ KG toM Jm Kset inUJ)
open GlobalTheory.PsCo.Pc1 (rM Mode)
open scoped Matrix
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcdConjLow
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.PsCo.PcdConjLow.signMatrix_mul_apply (g : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) :
    (Jm ε * g) a b = (if ε a then 1 else -1) * g a b := by sorry
