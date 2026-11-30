-- Prove2me | Theorems.hex_d5.hex_54.Thm_Formalism_MainNotions_LeviCoordinates_rank_height_ranges
-- name    : Formalism.MainNotions.LeviCoordinates.rank_height_ranges
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:04:47.355978+00:00
-- url     : https://prove2.me/theorems/d5545cc1-48c6-50ac-9308-fb2267a45f18
-- title:
--   Levi Coordinates: rank height ranges
-- statement:
--   The Levi Coordinates construction uses the rank height ranges property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/BesselExistenceUniformOfFacts.lean#L62-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/BesselExistenceUniformOfFacts.lean#L62-L87

import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_e1.hex_d7.Def_Formalism_FlagUnipotentLattices_ThirdHeightFromSecond
import Definitions.hex_d0.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature

theorem Formalism.MainNotions.LeviCoordinates.rank_height_ranges (k r : ℕ) (b : Fin (2 * r + 2) → ℝ) (hk : 1 ≤ k) (hG : GapBig k r b) :
    ∃ h : ℝ, LowGapGe h r b ∧
      120 * (rk48 k r : ℝ) * (((r : ℝ) + 1) * Real.sqrt ((r : ℝ) + 1)) ≤ h ∧
      16 * (((rk48 k r ^ 2 / 2 + 1 : ℕ) : ℝ)) * Real.sqrt ((r : ℝ) + 1) + 16 * ((rk48 k r : ℝ) - 1) * ((r : ℝ) + 1) < h ∧
      16 * (rk48 k r : ℝ) ^ 2 * Real.sqrt ((r : ℝ) + 1) ≤ h := by sorry
