-- Prove2me | Theorems.hex_8b.hex_f5.Thm_GlobalTheory_CyclotomicCompletion_exists_place_above
-- name    : GlobalTheory.CyclotomicCompletion.exists_place_above
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:40:10.932249+00:00
-- url     : https://prove2.me/theorems/8bf5a63a-1f89-53fa-84b9-752d829f14b3
-- title:
--   Cyclotomic Completion: exists place above
-- statement:
--   The Cyclotomic Completion construction uses the exists place above property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCompleteDvrPrimitiveRoot.lean#L8-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCompleteDvrPrimitiveRoot.lean#L8-L21

import Mathlib
import Definitions.hex_46.hex_45.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsAbsoluteValueOfIsDiscreteValuationRing
import Definitions.hex_a9.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompleteDvrPrimitiveRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing
open GlobalTheory GlobalTheory.CyclotomicCompletion

theorem GlobalTheory.CyclotomicCompletion.exists_place_above (K : Type) [Field K] [NumberField K] {l : ℕ} (hl : l.Prime) :
    ∃ v : HeightOneSpectrum (𝓞 K), (l : 𝓞 K) ∈ v.asIdeal := by sorry
