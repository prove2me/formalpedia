-- Prove2me | Theorems.hex_b2.hex_b1.Thm_Formalism_MainNotions_SelectionLemmas_Pf_mem_tan_zero
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.mem_tan_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:44:32.278846+00:00
-- url     : https://prove2.me/theorems/b2b1eeb0-3dba-5da4-b3d1-ee9abab0e437
-- title:
--   Pf: mem tan zero
-- statement:
--   The Pf construction uses the mem tan zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DiscPowerMonomialMemSupported.lean#L77-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DiscPowerMonomialMemSupported.lean#L77-L82

import Definitions.hex_2e.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerTimesMonomial
import Definitions.hex_ec.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerMonomialMemSupported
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
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}

theorem Formalism.MainNotions.SelectionLemmas.Pf.mem_tan_zero (hX : X.Hyp p K) (j : ℤ) {dd : Fin (segN X.F j) → ℕ}
    (P : PPath (r + K) (segN X.F j) (segLL X.F j) dd) (s : Fin (segN X.F j + 1)) (hs : s.val ≤ r) (c : Fin K) :
    tanPart P.mu s c = 0 := by sorry
