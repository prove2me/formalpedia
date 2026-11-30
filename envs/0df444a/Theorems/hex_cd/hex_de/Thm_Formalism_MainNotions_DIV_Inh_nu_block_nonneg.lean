-- Prove2me | Theorems.hex_cd.hex_de.Thm_Formalism_MainNotions_DIV_Inh_nu_block_nonneg
-- name    : Formalism.MainNotions.DIV.Inh.nu_block_nonneg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:18:54.461537+00:00
-- url     : https://prove2.me/theorems/cdde4c4e-8aea-5ae4-94fa-9f012c2832be
-- title:
--   Inh: nu block nonneg
-- statement:
--   The Inh construction uses the nu block nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitPlaces.lean#L178-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitPlaces.lean#L178-L192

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

theorem Formalism.MainNotions.DIV.Inh.nu_block_nonneg (i : ℕ) (hi : i < D.R.m) : ∀ d a : ℕ, a + d = i →
    0 ≤ nuE D τ i - nuE D τ a - ((i : ℚ) - (a : ℚ)) * ((D.R.t : ℚ) + 1) := by sorry
