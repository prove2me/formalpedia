-- Prove2me | Theorems.hex_ba.hex_b1.Thm_GlobalTheory_JSW_MirCinf_rowCutInf_apply
-- name    : GlobalTheory.JSW.MirCinf.rowCutInf_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:57:44.60803+00:00
-- url     : https://prove2.me/theorems/bab158c1-6892-5c53-88f7-130be3f86ddb
-- title:
--   Mir Cinf: row Cut Inf apply
-- statement:
--   The Mir Cinf construction uses the row Cut Inf apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSectionMatrixInvertibleLevelReduction.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSectionMatrixInvertibleLevelReduction.lean#L41-L44

import Mathlib
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnMatInfOfIsUnit
import Definitions.hex_05.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecMatEqAdd
import Definitions.hex_42.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSectionMatrixInvertibleLevelReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.JSW GlobalTheory.JSW.MirCinf MeasureTheory
open scoped FourierTransform ContDiff
noncomputable section
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirCinf
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

theorem GlobalTheory.JSW.MirCinf.rowCutInf_apply (ρ : Fin n) (g : GL (Fin n) (Cinf E)) (w : InfinitePlace E) (l : Fin n) :
    rowCutInf ρ (g : Matrix (Fin n) (Fin n) (Cinf E)) l w = rowCut ρ ((compGL w g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) l := by sorry
