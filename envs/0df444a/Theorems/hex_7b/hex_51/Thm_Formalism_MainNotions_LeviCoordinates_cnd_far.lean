-- Prove2me | Theorems.hex_7b.hex_51.Thm_Formalism_MainNotions_LeviCoordinates_cnd_far
-- name    : Formalism.MainNotions.LeviCoordinates.cnd_far
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:21:23.357589+00:00
-- url     : https://prove2.me/theorems/7b51021e-7e57-5604-8506-f27979bdae85
-- title:
--   Levi Coordinates: cnd far
-- statement:
--   The Levi Coordinates construction uses the cnd far property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CndTauSLeHalf.lean#L57-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CndTauSLeHalf.lean#L57-L90

import Definitions.hex_f1.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDefs
import Definitions.hex_4f.hex_fb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndTauSLeHalf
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
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma

theorem Formalism.MainNotions.LeviCoordinates.cnd_far {X : CData} (S : CSize X) (C₁ : ℝ) (hn : 1 ≤ X.I.n) (hY : 2 ≤ cn_Y X) (hst : S.Strata)
    (hP : S.PackCount) : X.FarCount (X.Acnt C₁) (2 * (X.I.n : ℝ) ^ 2) (S.Mod C₁) := by sorry
