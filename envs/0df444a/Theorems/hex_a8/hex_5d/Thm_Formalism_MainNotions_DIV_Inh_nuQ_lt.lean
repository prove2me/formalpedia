-- Prove2me | Theorems.hex_a8.hex_5d.Thm_Formalism_MainNotions_DIV_Inh_nuQ_lt
-- name    : Formalism.MainNotions.DIV.Inh.nuQ_lt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T09:21:37.375003+00:00
-- url     : https://prove2.me/theorems/a85d44a1-47ce-448a-94e7-17460dfb3093
-- title:
--   Inh: nu Q lt
-- statement:
--   The Inh construction uses the nu Q lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitPlaces.lean#L114-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitPlaces.lean#L114-L119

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
variable (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau)

theorem Formalism.MainNotions.DIV.Inh.nuQ_lt (i r : ℕ) (hr : r < D.R.k) :
    nuQ D u τ i r = (D.hcW u τ).u ⟨r, hr⟩ + nuE D τ i - (D.R.k : ℚ) - (2 * (i : ℚ) + 1) * ((D.R.t : ℚ) + 1) / 2 + 1 / 2 + r := by sorry
