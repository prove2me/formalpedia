-- Prove2me | Theorems.hex_b6.hex_26.Thm_DiscreteGroups_sglob_DzRed_longElt_inv
-- name    : DiscreteGroups.sglob.DzRed.longElt_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:38:09.415261+00:00
-- url     : https://prove2.me/theorems/b626200c-1cb6-5622-a0e3-d8ee8bb8679b
-- title:
--   Dz Red: long Elt inv
-- statement:
--   The Dz Red construction uses the long Elt inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedTil.lean#L15-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedTil.lean#L15-L15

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

theorem DiscreteGroups.sglob.DzRed.longElt_inv (n : ℕ) : (longElt n R)⁻¹ = longElt n R := by sorry
