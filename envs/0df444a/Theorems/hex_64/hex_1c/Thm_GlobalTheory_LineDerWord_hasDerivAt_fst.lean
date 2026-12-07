-- Prove2me | Theorems.hex_64.hex_1c.Thm_GlobalTheory_LineDerWord_hasDerivAt_fst
-- name    : GlobalTheory.LineDerWord.hasDerivAt_fst
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:11:28.621945+00:00
-- url     : https://prove2.me/theorems/641ca685-7b5a-52da-a374-a4ecf9419def
-- title:
--   Line Der Word: has Deriv At fst
-- statement:
--   The Line Der Word construction uses the has Deriv At fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineDerivativeCommTranslate.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineDerivativeCommTranslate.lean#L23-L28

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_44.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDerivativeCommTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.LineDerWord

theorem GlobalTheory.LineDerWord.hasDerivAt_fst {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (G : ℝ × Y → ℂ)
    (hG : ContDiff ℝ ∞ G) (s : ℝ) (y : Y) :
    HasDerivAt (fun s' : ℝ => G (s', y)) (fderiv ℝ G (s, y) (1, 0)) s := by sorry
