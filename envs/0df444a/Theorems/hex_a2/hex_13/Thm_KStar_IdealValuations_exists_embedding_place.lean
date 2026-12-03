-- Prove2me | Theorems.hex_a2.hex_13.Thm_KStar_IdealValuations_exists_embedding_place
-- name    : KStar.IdealValuations.exists_embedding_place
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T23:46:27.590336+00:00
-- url     : https://prove2.me/theorems/a2135999-89ed-5587-b833-d38598e1f99d
-- title:
--   Ideal Valuations: exists embedding place
-- statement:
--   The Ideal Valuations construction uses the exists embedding place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IdealValuations/LocComplY.lean#L83-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IdealValuations/LocComplY.lean#L83-L108

import Definitions.hex_dd.hex_3e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_LocDefY
import Definitions.hex_dc.hex_6f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemOfAdjoinTop
import Definitions.hex_e6.hex_1f.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_LocComplY
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open KStar.TotallyRealRoots
open KStar KStar.IdealValuations
variable {l : ℕ} [Fact l.Prime]
variable {E : Type*} [Field E] [NumberField E]

theorem KStar.IdealValuations.exists_embedding_place (v : HeightOneSpectrum (𝓞 E)) (hv : (l : 𝓞 E) ∈ v.asIdeal) :
    ∃ j : E →+* PadicAlgCl l, ∀ x : 𝓞 E, ‖j (x : E)‖ < 1 ↔ x ∈ v.asIdeal := by sorry
