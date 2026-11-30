-- Prove2me | Theorems.hex_db.hex_3d.Thm_Formalism_MainNotions_SelectionLemmas_Pf_degAt_disc_power_monomial
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.degAt_disc_power_monomial
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:23:37.23254+00:00
-- url     : https://prove2.me/theorems/db3d674e-5677-5b47-be40-efaa5fa04ce3
-- title:
--   Pf: deg At disc power monomial
-- statement:
--   The Pf construction uses the deg At disc power monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DiscPowerMonomialDegreeAtW.lean#L48-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DiscPowerMonomialDegreeAtW.lean#L48-L53

import Definitions.hex_ec.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerMonomialMemSupported
import Definitions.hex_65.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerMonomialDegreeAtW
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

theorem Formalism.MainNotions.SelectionLemmas.Pf.degAt_disc_power_monomial (O : Type) [CommRing O] (j : ℤ) (b : ℤ → ℕ) (x : ℤ) :
    DegAt x (X.discPowerMonomialDegree p K j b x) (X.discPowerTimesMonomial p K O j b) := by sorry
