-- Prove2me | Theorems.hex_76.hex_5d.Thm_DiscreteGroups_sglob_DzRed_corner_mul
-- name    : DiscreteGroups.sglob.DzRed.corner_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:50:12.951239+00:00
-- url     : https://prove2.me/theorems/765d379b-444f-457b-b9f6-0ea6c73c26f8
-- title:
--   Dz Red: corner mul
-- statement:
--   The Dz Red construction uses the corner mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedTil.lean#L86-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedTil.lean#L86-L87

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

theorem DiscreteGroups.sglob.DzRed.corner_mul {m : ℕ} (x y : GL (Fin m) R) : corner (x * y) = corner x * corner y := by sorry
