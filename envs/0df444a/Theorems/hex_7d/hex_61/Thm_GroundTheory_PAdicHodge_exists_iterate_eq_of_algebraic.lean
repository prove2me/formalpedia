-- Prove2me | Theorems.hex_7d.hex_61.Thm_GroundTheory_PAdicHodge_exists_iterate_eq_of_algebraic
-- name    : GroundTheory.PAdicHodge.exists_iterate_eq_of_algebraic
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:59:50.260685+00:00
-- url     : https://prove2.me/theorems/7d61f8b7-b332-58cf-bc5d-0ed9b0ee552f
-- title:
--   PAdic Hodge: exists iterate eq of algebraic
-- statement:
--   The PAdic Hodge construction uses the exists iterate eq of algebraic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsNormLeOfNormLtOneFinite.lean#L111-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsNormLeOfNormLtOneFinite.lean#L111-L130

import Mathlib
import Definitions.hex_2d.hex_07.Def_GroundTheory_PAdicHodge_WAKummerLog
import Definitions.hex_ed.hex_e4.Def_GroundTheory_PAdicHodge_BCrisRegularFinal
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
import Definitions.hex_66.hex_0c.Def_GroundTheory_PAdicHodge_AxLemma
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Definitions.hex_5c.hex_44.Def_GroundTheory_PAdicHodge_ExistsNormLeOfNormLtOneFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open _root_.WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [hp : Fact p.Prime]

theorem GroundTheory.PAdicHodge.exists_iterate_eq_of_algebraic {R F : Type*} [CommRing R] [Field F] [Algebra ℚ_[p] R]
    [Algebra ℚ_[p] F] (ι : R →ₐ[ℚ_[p]] F) (hι : Function.Injective ι) (f : R →ₐ[ℚ_[p]] R) {μ : R}
    (hμ : IsAlgebraic ℚ_[p] (ι μ)) : ∃ n d, 0 < d ∧ f^[n + d] μ = f^[n] μ := by sorry
