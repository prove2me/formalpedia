-- Prove2me | Theorems.hex_c5.hex_27.Thm_Formalism_MainNotions_SelectionLemmas_Pf_tangent_degree_zero_at_w
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.tangent_degree_zero_at_w
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:45:59.487988+00:00
-- url     : https://prove2.me/theorems/c5278965-1fd0-5c11-97f5-3537f0d711a5
-- title:
--   Pf: tangent degree zero at w
-- statement:
--   The Pf construction uses the tangent degree zero at w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DiscPowerMonomialMemSupported.lean#L84-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DiscPowerMonomialMemSupported.lean#L84-L96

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

theorem Formalism.MainNotions.SelectionLemmas.Pf.tangent_degree_zero_at_w (hX : X.Hyp p K) (j : ℤ) {dd b'' : Fin (segN X.F j) → ℕ}
    (P : PPath (r + K) (segN X.F j) (segLL X.F j) dd) (P2 : PPath K (segN X.F j) (segLL X.F j) b'')
    (h2 : P2.mu = tanPart P.mu) (i : Fin (segN X.F j)) (hW : X.F.IsW j (segE X.F j i)) : b'' i = 0 := by sorry
