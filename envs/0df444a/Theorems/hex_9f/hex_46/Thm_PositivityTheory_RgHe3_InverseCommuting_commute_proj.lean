-- Prove2me | Theorems.hex_9f.hex_46.Thm_PositivityTheory_RgHe3_InverseCommuting_commute_proj
-- name    : PositivityTheory.RgHe3.InverseCommuting.commute_proj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:29:57.613124+00:00
-- url     : https://prove2.me/theorems/9f469cc5-986d-5141-b879-01515c72fe22
-- title:
--   Inverse Commuting: commute proj
-- statement:
--   The Inverse Commuting construction uses the commute proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/ProjectionCommutation/InverseHolds.lean#L13-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/ProjectionCommutation/InverseHolds.lean#L13-L41

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Definitions.hex_84.hex_85.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_ProjectionCommutation_InverseHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open PositivityTheory.RgHe3.InverseCommuting
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem PositivityTheory.RgHe3.InverseCommuting.commute_proj (K : Submodule ℂ H) [K.HasOrthogonalProjection] (A : H →L[ℂ] H)
    (hA : ∀ x ∈ K, A x ∈ K) (hA' : ∀ x ∈ K, ContinuousLinearMap.adjoint A x ∈ K) :
    Commute K.starProjection A := by sorry
