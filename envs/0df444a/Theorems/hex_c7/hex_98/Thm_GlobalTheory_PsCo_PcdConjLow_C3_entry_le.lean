-- Prove2me | Theorems.hex_c7.hex_98.Thm_GlobalTheory_PsCo_PcdConjLow_C3_entry_le
-- name    : GlobalTheory.PsCo.PcdConjLow.C3.entry_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:46:46.124652+00:00
-- url     : https://prove2.me/theorems/c7988222-c4a5-5eae-bbb3-dbba65cd2474
-- title:
--   C3: entry le
-- statement:
--   The C3 construction uses the entry le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjTransposeSignFormDiagEqSignedSumCol.lean#L483-L489
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjTransposeSignFormDiagEqSignedSumCol.lean#L483-L489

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
open scoped Matrix
open Formalism.REAL (UJ KG toM)
open GlobalTheory.PsCo.Pc1 (rM Mode)
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcdConjLow
open GlobalTheory.PsCo.PcdConjLow.C3
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.PsCo.PcdConjLow.C3.entry_le (g : Matrix (Fin n) (Fin n) ℂ) (hg : Formalism.REAL.inUJ ε g) (i j : Fin n) :
    ‖g i j‖ ^ 2 ≤ n + 4 * rM ε g := by sorry
