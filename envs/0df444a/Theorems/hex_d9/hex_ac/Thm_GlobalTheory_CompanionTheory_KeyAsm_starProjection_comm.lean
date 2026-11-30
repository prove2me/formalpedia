-- Prove2me | Theorems.hex_d9.hex_ac.Thm_GlobalTheory_CompanionTheory_KeyAsm_starProjection_comm
-- name    : GlobalTheory.CompanionTheory.KeyAsm.starProjection_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:03:41.571796+00:00
-- url     : https://prove2.me/theorems/d9ace8cd-ad1f-51e1-a57a-04b181592cd6
-- title:
--   Key Asm: star Projection comm
-- statement:
--   The Key Asm construction uses the star Projection comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KeyPropositionOfComponents.lean#L21-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KeyPropositionOfComponents.lean#L21-L34

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_36.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfChar
import Definitions.hex_bb.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_KFacts
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Definitions.hex_06.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KeyPropositionOfComponents
import Theorems.hex_79.hex_16.Thm_ReciprocityTheory_ChartRestriction_DS_starProjection_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KeyAsm
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 PositivityTheory.RgDs PositivityTheory.RgDs.K
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.KeyAsm.starProjection_comm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Submodule ℂ H) [S.HasOrthogonalProjection] (U U' : H →L[ℂ] H) (hU : ∀ v, ‖U v‖ = ‖v‖)
    (hUU' : ∀ v, U (U' v) = v) (hS : ∀ v ∈ S, U v ∈ S) (hS' : ∀ v ∈ S, U' v ∈ S) (x : H) :
    S.starProjection (U x) = U (S.starProjection x) := by sorry
