-- Prove2me | Theorems.hex_bc.hex_3b.Thm_Formalism_MainNotions_DIV_Inh_aPlusQ_anti
-- name    : Formalism.MainNotions.DIV.Inh.aPlusQ_anti
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T09:24:52.713891+00:00
-- url     : https://prove2.me/theorems/bc3be230-9f40-5e07-8a83-66036b62dff6
-- title:
--   Inh: a Plus Q anti
-- statement:
--   The Inh construction uses the a Plus Q anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/LiftErrorLocal.lean#L233-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/LiftErrorLocal.lean#L233-L240

import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_6a.hex_9c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_LiftErrorLocal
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
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions

theorem Formalism.MainNotions.DIV.Inh.aPlusQ_anti (D : D7) (j : ℕ) (τ : D.what₂.Tau) {a b : ℕ} (hab : a ≤ b) (hb : b < D.R.k - 1 + D.R.m) :
    DV.aPlusQ D j τ b ≤ DV.aPlusQ D j τ a := by sorry
