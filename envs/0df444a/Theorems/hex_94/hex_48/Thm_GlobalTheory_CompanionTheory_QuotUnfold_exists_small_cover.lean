-- Prove2me | Theorems.hex_94.hex_48.Thm_GlobalTheory_CompanionTheory_QuotUnfold_exists_small_cover
-- name    : GlobalTheory.CompanionTheory.QuotUnfold.exists_small_cover
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:37:12.901941+00:00
-- url     : https://prove2.me/theorems/94483b70-1b52-541f-aa6c-d1697988e230
-- title:
--   Quot Unfold: exists small cover
-- statement:
--   The Quot Unfold construction uses the exists small cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralTsumEnormNeTop.lean#L32-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralTsumEnormNeTop.lean#L32-L52

import Mathlib
import Definitions.hex_86.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_InvTransposeGLInvTransposeGL
import Definitions.hex_a1.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralNonnegNormaliserEq
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Pointwise
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotUnfold
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem GlobalTheory.CompanionTheory.QuotUnfold.exists_small_cover [SecondCountableTopology G] (H : Subgroup G) [DiscreteTopology H] :
    ∃ u : ℕ → Set G, (∀ i, IsOpen (u i)) ∧ (∀ g, ∃ i, g ∈ u i) ∧
      ∀ i, ∀ a ∈ u i, ∀ b ∈ u i, a * b⁻¹ ∈ H → a = b := by sorry
