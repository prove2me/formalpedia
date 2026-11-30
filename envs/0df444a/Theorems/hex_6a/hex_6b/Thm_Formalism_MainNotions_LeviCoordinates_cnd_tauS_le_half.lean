-- Prove2me | Theorems.hex_6a.hex_6b.Thm_Formalism_MainNotions_LeviCoordinates_cnd_tauS_le_half
-- name    : Formalism.MainNotions.LeviCoordinates.cnd_tauS_le_half
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T07:25:41.157056+00:00
-- url     : https://prove2.me/theorems/6a6bc043-49d6-4d8c-bba4-03e1e762271c
-- title:
--   Levi Coordinates: cnd tau S le half
-- statement:
--   The Levi Coordinates construction uses the cnd tau S le half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CndTauSLeHalf.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CndTauSLeHalf.lean#L22-L31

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

theorem Formalism.MainNotions.LeviCoordinates.cnd_tauS_le_half (X : CData) {C₁ : ℝ} (hC₁ : 1 ≤ C₁) (hq : 1 ≤ X.qq) (hY : 2 ≤ cn_Y X) :
    cn_tauS X C₁ ≤ 1 / 2 := by sorry
