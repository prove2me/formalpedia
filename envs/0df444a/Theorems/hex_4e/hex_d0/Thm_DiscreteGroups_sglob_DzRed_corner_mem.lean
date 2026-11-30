-- Prove2me | Theorems.hex_4e.hex_d0.Thm_DiscreteGroups_sglob_DzRed_corner_mem
-- name    : DiscreteGroups.sglob.DzRed.corner_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:38:21.219989+00:00
-- url     : https://prove2.me/theorems/4ed028d3-c873-5bd5-9325-6398c2aac753
-- title:
--   Dz Red: corner mem
-- statement:
--   The Dz Red construction uses the corner mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedTil.lean#L95-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedTil.lean#L95-L109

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

theorem DiscreteGroups.sglob.DzRed.corner_mem {m : ℕ} {b : GL (Fin m) R} (hb : b ∈ unipB R (Fin m)) : corner b ∈ unipB R (Fin (m + 1)) := by sorry
