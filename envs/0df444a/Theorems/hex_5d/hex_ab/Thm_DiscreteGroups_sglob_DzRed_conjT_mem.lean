-- Prove2me | Theorems.hex_5d.hex_ab.Thm_DiscreteGroups_sglob_DzRed_conjT_mem
-- name    : DiscreteGroups.sglob.DzRed.conjT_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:38:21.336456+00:00
-- url     : https://prove2.me/theorems/5dab2b60-0691-58bc-a2a9-d8f4e9f4e7f6
-- title:
--   Dz Red: conj T mem
-- statement:
--   The Dz Red construction uses the conj T mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedTil.lean#L44-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedTil.lean#L44-L51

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

theorem DiscreteGroups.sglob.DzRed.conjT_mem {n : ℕ} {a : GL (Fin n) R} (ha : a ∈ unipB R (Fin n)) :
    longElt n R * GlobalTheory.CuspRep.invT n R a * (longElt n R)⁻¹ ∈ unipB R (Fin n) := by sorry
