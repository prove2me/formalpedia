-- Prove2me | Theorems.hex_75.hex_75.Thm_GlobalTheory_PsCo_PcdConjLow_C3_rM_eq_sum
-- name    : GlobalTheory.PsCo.PcdConjLow.C3.rM_eq_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:46:54.302427+00:00
-- url     : https://prove2.me/theorems/7575009d-37be-5330-afd3-2786ee444965
-- title:
--   C3: r M eq sum
-- statement:
--   The C3 construction uses the r M eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjTransposeSignFormDiagEqSignedSumCol.lean#L453-L458
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjTransposeSignFormDiagEqSignedSumCol.lean#L453-L458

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

theorem GlobalTheory.PsCo.PcdConjLow.C3.rM_eq_sum (g : Matrix (Fin n) (Fin n) ℂ) :
    rM ε g = ∑ i, ∑ j, ‖g i j‖ ^ 2 * (((1 - sg ε i * sg ε j) + (sg ε i - sg ε j)) / 4) := by sorry
