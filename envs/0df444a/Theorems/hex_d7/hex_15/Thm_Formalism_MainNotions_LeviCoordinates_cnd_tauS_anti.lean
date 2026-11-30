-- Prove2me | Theorems.hex_d7.hex_15.Thm_Formalism_MainNotions_LeviCoordinates_cnd_tauS_anti
-- name    : Formalism.MainNotions.LeviCoordinates.cnd_tauS_anti
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T09:24:45.241511+00:00
-- url     : https://prove2.me/theorems/d715bf2a-994f-4d6b-9be5-886cae0b6039
-- title:
--   Levi Coordinates: cnd tau S anti
-- statement:
--   The Levi Coordinates construction uses the cnd tau S anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CndTauSLeHalf.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CndTauSLeHalf.lean#L33-L36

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

theorem Formalism.MainNotions.LeviCoordinates.cnd_tauS_anti (X : CData) {C₁ C₁' : ℝ} (h : C₁ ≤ C₁') (hY : 2 ≤ cn_Y X) :
    cn_tauS X C₁' ≤ cn_tauS X C₁ := by sorry
