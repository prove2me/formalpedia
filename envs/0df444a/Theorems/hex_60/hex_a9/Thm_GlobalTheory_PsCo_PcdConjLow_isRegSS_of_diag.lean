-- Prove2me | Theorems.hex_60.hex_a9.Thm_GlobalTheory_PsCo_PcdConjLow_isRegSS_of_diag
-- name    : GlobalTheory.PsCo.PcdConjLow.isRegSS_of_diag
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:41:17.538182+00:00
-- url     : https://prove2.me/theorems/60a9fa2b-7405-5dfc-9a64-cf74b02cb944
-- title:
--   Pcd Conj Low: is Reg SS of diag
-- statement:
--   The Pcd Conj Low construction uses the is Reg SS of diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjTransposeSignFormDiagEqSignedSumCol.lean#L552-L556
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjTransposeSignFormDiagEqSignedSumCol.lean#L552-L556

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
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcdConjLow

theorem GlobalTheory.PsCo.PcdConjLow.isRegSS_of_diag {n : ℕ} {ε : Fin n → Bool} (s : UJ ε) (d : Fin n → ℂ)
    (hs : toM s = Matrix.diagonal d) (hd : Function.Injective d) : GlobalTheory.Orb.IsRegSS (GlobalTheory.Orb.ujMat ε s) := by sorry
