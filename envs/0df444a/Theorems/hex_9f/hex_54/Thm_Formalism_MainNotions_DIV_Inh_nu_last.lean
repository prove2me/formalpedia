-- Prove2me | Theorems.hex_9f.hex_54.Thm_Formalism_MainNotions_DIV_Inh_nu_last
-- name    : Formalism.MainNotions.DIV.Inh.nu_last
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:26:16.527292+00:00
-- url     : https://prove2.me/theorems/9f54164b-5baf-5cbc-aeaa-9cc2024513a6
-- title:
--   Inh: nu last
-- statement:
--   The Inh construction uses the nu last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitPlaces.lean#L167-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitPlaces.lean#L167-L176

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

theorem Formalism.MainNotions.DIV.Inh.nu_last (hk : 0 < D.R.k) :
    ((D.R.t : ℚ) + 3) / 2 < (D.hcW u τ).u ⟨D.R.k - 1, by omega⟩ + nuE D τ 0 := by sorry
