-- Prove2me | Theorems.hex_a7.hex_13.Thm_GlobalTheory_PsCo_PcdConjLow_mul_J_conj
-- name    : GlobalTheory.PsCo.PcdConjLow.mul_J_conj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:37:22.934153+00:00
-- url     : https://prove2.me/theorems/a713ee0c-5b99-53b1-815f-52762d4ed19e
-- title:
--   Pcd Conj Low: mul J conj
-- statement:
--   The Pcd Conj Low construction uses the mul J conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjTransposeSignFormDiagEqSignedSumCol.lean#L31-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjTransposeSignFormDiagEqSignedSumCol.lean#L31-L40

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
open GlobalTheory.PsCo.Pc1 (rM Mode)
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcdConjLow
open Matrix
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.PsCo.PcdConjLow.mul_J_conj (Y : Matrix (Fin n) (Fin n) ℂ) (h : Yᴴ * Formalism.REAL.Jm ε * Y = Formalism.REAL.Jm ε) :
    Y * Formalism.REAL.Jm ε * Yᴴ = Formalism.REAL.Jm ε := by sorry
