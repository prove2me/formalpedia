-- Prove2me | Theorems.hex_93.hex_3c.Thm_GlobalTheory_LineDerWord_contDiff_cons
-- name    : GlobalTheory.LineDerWord.contDiff_cons
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:11:48.344866+00:00
-- url     : https://prove2.me/theorems/933c8677-b15a-5f69-b55f-356511698820
-- title:
--   Line Der Word: cont Diff cons
-- statement:
--   The Line Der Word construction uses the cont Diff cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineDerivativeCommTranslate.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineDerivativeCommTranslate.lean#L16-L21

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

theorem GlobalTheory.LineDerWord.contDiff_cons (k : ℕ) {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    ContDiff ℝ ∞ (fun p : (Fin k → ℝ) × (ℝ × Y) => (Fin.cons p.2.1 p.1 : Fin (k+1) → ℝ)) := by sorry
