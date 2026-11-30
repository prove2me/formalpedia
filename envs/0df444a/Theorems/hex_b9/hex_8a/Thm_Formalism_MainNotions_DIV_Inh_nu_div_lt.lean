-- Prove2me | Theorems.hex_b9.hex_8a.Thm_Formalism_MainNotions_DIV_Inh_nu_div_lt
-- name    : Formalism.MainNotions.DIV.Inh.nu_div_lt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T09:30:19.236949+00:00
-- url     : https://prove2.me/theorems/b98a9239-27ec-583f-aac4-fff2f87e2fff
-- title:
--   Inh: nu div lt
-- statement:
--   The Inh construction uses the nu div lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitPlaces.lean#L121-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitPlaces.lean#L121-L127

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

theorem Formalism.MainNotions.DIV.Inh.nu_div_lt (i r : ℕ) (hrN : r < D.R.N i) : (r - D.R.k) / (D.R.t + 1) < i ∨ r < D.R.k := by sorry
