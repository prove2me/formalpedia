-- Prove2me | Theorems.hex_5e.hex_e1.Thm_DiscreteGroups_sglob_DzRed_corner_cs_last
-- name    : DiscreteGroups.sglob.DzRed.corner_cs_last
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:38:55.975565+00:00
-- url     : https://prove2.me/theorems/5ee12c5c-b532-5ea1-9f79-166ec929ee7d
-- title:
--   Dz Red: corner cs last
-- statement:
--   The Dz Red construction uses the corner cs last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedTil.lean#L74-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedTil.lean#L74-L76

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

theorem DiscreteGroups.sglob.DzRed.corner_cs_last {m : ℕ} (g : GL (Fin m) R) (i : Fin m) :
    (corner g : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i.castSucc (Fin.last m) = 0 := by sorry
