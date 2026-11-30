-- Prove2me | Theorems.hex_80.hex_70.Thm_GlobalTheory_Member_isDedFrac_away
-- name    : GlobalTheory.Member.isDedFrac_away
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:48:27.134363+00:00
-- url     : https://prove2.me/theorems/8070fd78-3a21-4637-b2a1-354096a675b5
-- title:
--   Member: is Ded Frac away
-- statement:
--   The Member construction uses the is Ded Frac away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsDedFracLocalizationAway.lean#L7-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsDedFracLocalizationAway.lean#L7-L19

import Mathlib
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_cb.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDedFracLocalizationAway
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Models
open GlobalTheory GlobalTheory.Member

theorem GlobalTheory.Member.isDedFrac_away : ∀ (O F : Type) [CommRing O] [Field F] (β : O →+* F) (x : O), β x ≠ 0 → IsDedFrac β →
    ∀ (ω : Localization.Away x →+* F), ω.comp (algebraMap O (Localization.Away x)) = β → IsDedFrac ω := by sorry
