-- Prove2me | Theorems.hex_b3.hex_cd.Thm_Formalism_MainNotions_DIV_Inh_nuPart_of_Ent
-- name    : Formalism.MainNotions.DIV.Inh.nuPart_of_Ent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:50:34.363331+00:00
-- url     : https://prove2.me/theorems/b3cd0dbf-5e68-51ad-b99d-095d08c49a71
-- title:
--   Inh: nu Part of Ent
-- statement:
--   The Inh construction uses the nu Part of Ent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitPlaces.lean#L294-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitPlaces.lean#L294-L297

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

theorem Formalism.MainNotions.DIV.Inh.nuPart_of_Ent {D : D7} (E : Ent D) (u : D.what₂.Word) (i : ℕ) (hi : i < D.R.m) (z : OrbitPlaces.Pl D) :
    ∃ f : ℕ → ℕ, Antitone f ∧
      ∀ r, ((f r : ℕ) : ℝ) = if r < D.R.N i then DV.nuRow D u (i + 1) (tauPl D z) r else 0 := by sorry
