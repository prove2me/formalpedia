-- Prove2me | Theorems.hex_b0.hex_f0.Thm_Formalism_MainNotions_DIV_Inh_rowLen_ydOf
-- name    : Formalism.MainNotions.DIV.Inh.rowLen_ydOf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:18:25.854745+00:00
-- url     : https://prove2.me/theorems/b0f020e5-798b-5641-a32e-7b6d07ba6613
-- title:
--   Inh: row Len yd Of
-- statement:
--   The Inh construction uses the row Len yd Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitPlaces.lean#L29-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitPlaces.lean#L29-L42

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_27.hex_e9.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.OrbitPlaces

theorem Formalism.MainNotions.DIV.Inh.rowLen_ydOf (f : ℕ → ℕ) (hf : Antitone f) (N : ℕ) (h0 : ∀ r, N ≤ r → f r = 0) (r : ℕ) :
    (ydOf f hf N).rowLen r = f r := by sorry
