-- Prove2me | Theorems.hex_55.hex_a6.Thm_Formalism_MainNotions_ColumnSystems_Pf_rankOnDigits_cast
-- name    : Formalism.MainNotions.ColumnSystems.Pf.rankOnDigits_cast
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:23:40.548769+00:00
-- url     : https://prove2.me/theorems/55a61f18-8206-555b-96c1-93c22b262873
-- title:
--   Pf: rank On Digits cast
-- statement:
--   The Pf construction uses the rank On Digits cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/RankOnDigitsCast.lean#L47-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/RankOnDigitsCast.lean#L47-L59

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_d3.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RankOnDigitsCast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G

theorem Formalism.MainNotions.ColumnSystems.Pf.rankOnDigits_cast (hB : BlockRankAt) (hY : DimYAt) (C0 CE1 CE2 : ℝ) (X : Loc) [NeZero X.m] [Fact X.p.Prime]
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (Sd : UniformizedDVR X.p O)
    (j : Fin (numSeg X.TT)) (m : ℝ) (rz ry : Fin (segS X.TT j) → Fin (X.m + 1) → ℕ) :
    (rankOnDigits O C0 CE1 CE2 X j m rz ry : ℚ) = chainCount C0 CE1 CE2 X j m rz ry := by sorry
