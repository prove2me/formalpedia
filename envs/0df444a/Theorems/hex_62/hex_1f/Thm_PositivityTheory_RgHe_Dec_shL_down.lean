-- Prove2me | Theorems.hex_62.hex_1f.Thm_PositivityTheory_RgHe_Dec_shL_down
-- name    : PositivityTheory.RgHe.Dec.shL_down
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T14:34:10.665674+00:00
-- url     : https://prove2.me/theorems/621fa3be-5333-5a81-b9a9-317cf571fd3e
-- title:
--   Dec: sh L down
-- statement:
--   The Dec construction uses the sh L down property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/FlipDecomposition/OccurrenceOfWalk.lean#L173-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/FlipDecomposition/OccurrenceOfWalk.lean#L173-L183

import Definitions.hex_62.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_FlipDecAlt
import Definitions.hex_88.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_OccurrenceOfWalk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.Dec
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition
variable {n : ℕ}

theorem PositivityTheory.RgHe.Dec.shL_down (lam : Fin (n + 1) → ℝ) (b : Fin (n + 1) ⊕ Fin n → ℕ) (s : Fin (n + 1)) (hx : 0 < b (Sum.inl s)) :
    shL lam (Function.update b (Sum.inl s) (b (Sum.inl s) - 1)) = shL lam b - Pi.single s 1 := by sorry
