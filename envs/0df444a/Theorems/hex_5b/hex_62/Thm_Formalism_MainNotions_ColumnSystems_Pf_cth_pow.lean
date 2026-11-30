-- Prove2me | Theorems.hex_5b.hex_62.Thm_Formalism_MainNotions_ColumnSystems_Pf_cth_pow
-- name    : Formalism.MainNotions.ColumnSystems.Pf.cth_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:05:09.924142+00:00
-- url     : https://prove2.me/theorems/5b622d42-5404-5052-814b-1c2703176e46
-- title:
--   Pf: cth pow
-- statement:
--   The Pf construction uses the cth pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/CthMonomial.lean#L98-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/CthMonomial.lean#L98-L155

import Definitions.hex_19.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_TopOddNeEnd
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_6c.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_CthMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {K : Type} [Field K] {σ : Type}

theorem Formalism.MainNotions.ColumnSystems.Pf.cth_pow (v : σ) {E m : MvPolynomial σ K} (h1 : cth v 1 E = m) (h2 : ∀ a, 2 ≤ a → cth v a E = 0) (j l : ℕ) :
    cth v l (E ^ j) = ((j.choose l : ℕ) : K) • (E ^ (j - l) * m ^ l) := by sorry
