-- Prove2me | Theorems.hex_b0.hex_c1.Thm_Formalism_MainNotions_SelectionLemmas_Pf_riseA_eq_filter
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.riseA_eq_filter
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:57:47.966558+00:00
-- url     : https://prove2.me/theorems/b0c14af5-7335-570a-986a-71064b01aed8
-- title:
--   Pf: rise A eq filter
-- statement:
--   The Pf construction uses the rise A eq filter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/CardIcutFilter.lean#L139-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/CardIcutFilter.lean#L139-L147

import Definitions.hex_b7.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_MemColRangeOfLeEntry
import Definitions.hex_1a.hex_53.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LeIffLtColH
import Definitions.hex_b0.hex_aa.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_CardIcutFilter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {N r : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.riseA_eq_filter (n0 : ℕ) (ν : Fin (N + 1) → Fin r → ℤ) (c : ℤ) {t : ℕ} (ht : t ≤ r) :
    riseA n0 ν c t = (riseA n0 ν c r).filter fun m => r - 1 - m.val < t := by sorry
