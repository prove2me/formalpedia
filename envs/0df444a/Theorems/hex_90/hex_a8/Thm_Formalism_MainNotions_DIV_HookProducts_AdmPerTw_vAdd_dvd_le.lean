-- Prove2me | Theorems.hex_90.hex_a8.Thm_Formalism_MainNotions_DIV_HookProducts_AdmPerTw_vAdd_dvd_le
-- name    : Formalism.MainNotions.DIV.HookProducts.AdmPerTw.vAdd_dvd_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T14:49:20.036858+00:00
-- url     : https://prove2.me/theorems/90a82795-4e7e-559f-8ea5-258fa4bae177
-- title:
--   Adm Per Tw: v Add dvd le
-- statement:
--   The Adm Per Tw construction uses the v Add dvd le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/AdmPerTw.lean#L14-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/AdmPerTw.lean#L14-L40

import Mathlib
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_fc.hex_69.Def_Formalism_SharpRestriction_Divisibility_StatementFT_PeriodPointConditions
import Definitions.hex_92.hex_96.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AdmPerTw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.AdmPerTw
variable {D : D7}

theorem Formalism.MainNotions.DIV.HookProducts.AdmPerTw.vAdd_dvd_le (w : D.what₂.places.Pl) {n N : ℕ} (hN : N ≠ 0) (hd : n ∣ N) :
    (vAdd (D.plEq w) (n : D.what₂.LL) : ℝ) ≤ ur D w (padicValNat (D.what₂.places.resChar w) N : ℝ) := by sorry
