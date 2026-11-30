-- Prove2me | Theorems.hex_88.hex_d4.Thm_Formalism_MainNotions_ColumnSystems_Pf_blockRank_cast
-- name    : Formalism.MainNotions.ColumnSystems.Pf.blockRank_cast
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:07:41.274141+00:00
-- url     : https://prove2.me/theorems/88d47cc0-a4ee-42d3-90b2-b07225f185fb
-- title:
--   Pf: block Rank cast
-- statement:
--   The Pf construction uses the block Rank cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/RankOnDigitsCast.lean#L21-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/RankOnDigitsCast.lean#L21-L45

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

theorem Formalism.MainNotions.ColumnSystems.Pf.blockRank_cast (hB : BlockRankAt) (hY : DimYAt) (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (Sd : UniformizedDVR p O) {s r : ℕ} [NeZero r] (S : SegData s) (aTop : Fin s → ℕ)
    (aPlus : ℕ) (m : ℝ) (b : SegBlock s r) :
    (blockRank O p r S aTop aPlus m b : ℚ) =
      (let D := blockData p S aTop aPlus m b
       open Classical in
       ∑ᶠ x : (Fin D.T.t → ℕ) × ℕ, if D.LevelOK x.1 x.2 then
        chainSum (r := r) (D.lettersAt x.1 x.2) D.T.J D.T.thr * (sdXi r (D.B - x.2) : ℚ) else 0) := by sorry
