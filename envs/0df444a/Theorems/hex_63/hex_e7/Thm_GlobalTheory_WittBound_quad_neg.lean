-- Prove2me | Theorems.hex_63.hex_e7.Thm_GlobalTheory_WittBound_quad_neg
-- name    : GlobalTheory.WittBound.quad_neg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:21:30.70278+00:00
-- url     : https://prove2.me/theorems/63e74e16-0452-52d5-b81b-3bb0dc99c341
-- title:
--   Witt Bound: quad neg
-- statement:
--   The Witt Bound construction uses the quad neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittRankLeSkewSignature.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittRankLeSkewSignature.lean#L15-L17

import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeSkewSignature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory GlobalTheory.WittBound
open Matrix

theorem GlobalTheory.WittBound.quad_neg {n : Type} [Fintype n] (M : Matrix n n ℂ) (u : n → ℂ) :
    (-u) ⬝ᵥ (M *ᵥ star (-u)) = u ⬝ᵥ (M *ᵥ star u) := by sorry
