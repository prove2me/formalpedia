-- Prove2me | Theorems.hex_af.hex_55.Thm_Formalism_MainNotions_DIV_Inh_nuQ_ge
-- name    : Formalism.MainNotions.DIV.Inh.nuQ_ge
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T09:17:07.867875+00:00
-- url     : https://prove2.me/theorems/af55d767-48b4-412b-b551-948dd333d0f2
-- title:
--   Inh: nu Q ge
-- statement:
--   The Inh construction uses the nu Q ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitPlaces.lean#L129-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitPlaces.lean#L129-L151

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

theorem Formalism.MainNotions.DIV.Inh.nuQ_ge (i r : ℕ) (hi : i < D.R.m) (hk : D.R.k ≤ r) (hrN : r < D.R.N i) :
    nuQ D u τ i r = nuE D τ i - nuE D τ ((r - D.R.k) / (D.R.t + 1)) -
      ((i : ℚ) - (((r - D.R.k) / (D.R.t + 1) : ℕ) : ℚ)) * ((D.R.t : ℚ) + 1) := by sorry
