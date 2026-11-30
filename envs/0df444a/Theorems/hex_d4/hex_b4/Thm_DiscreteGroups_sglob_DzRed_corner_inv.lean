-- Prove2me | Theorems.hex_d4.hex_b4.Thm_DiscreteGroups_sglob_DzRed_corner_inv
-- name    : DiscreteGroups.sglob.DzRed.corner_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:39:44.986296+00:00
-- url     : https://prove2.me/theorems/d4b48bd7-3997-5cb9-aa3c-cff4ec4d2822
-- title:
--   Dz Red: corner inv
-- statement:
--   The Dz Red construction uses the corner inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedTil.lean#L92-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedTil.lean#L92-L93

import Mathlib
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzRed
variable {R : Type} [CommRing R]

theorem DiscreteGroups.sglob.DzRed.corner_inv {m : ℕ} (x : GL (Fin m) R) : corner x⁻¹ = (corner x)⁻¹ := by sorry
