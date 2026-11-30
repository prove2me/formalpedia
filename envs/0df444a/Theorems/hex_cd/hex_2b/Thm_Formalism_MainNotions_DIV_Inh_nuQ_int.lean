-- Prove2me | Theorems.hex_cd.hex_2b.Thm_Formalism_MainNotions_DIV_Inh_nuQ_int
-- name    : Formalism.MainNotions.DIV.Inh.nuQ_int
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:18:52.264277+00:00
-- url     : https://prove2.me/theorems/cd2b009c-39ca-587c-9bac-bc9367f998f0
-- title:
--   Inh: nu Q int
-- statement:
--   The Inh construction uses the nu Q int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitPlaces.lean#L247-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitPlaces.lean#L247-L265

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

theorem Formalism.MainNotions.DIV.Inh.nuQ_int (i r : ℕ) (hi : i < D.R.m) (h : r < D.R.N i) : ∃ z : ℤ, nuQ D u τ i r = z := by sorry
