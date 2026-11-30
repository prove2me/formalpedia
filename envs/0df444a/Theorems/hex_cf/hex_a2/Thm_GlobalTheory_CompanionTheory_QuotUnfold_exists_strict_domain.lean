-- Prove2me | Theorems.hex_cf.hex_a2.Thm_GlobalTheory_CompanionTheory_QuotUnfold_exists_strict_domain
-- name    : GlobalTheory.CompanionTheory.QuotUnfold.exists_strict_domain
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:30:37.963485+00:00
-- url     : https://prove2.me/theorems/cfa26ee4-b14a-5f25-85c8-ddf103fb04b1
-- title:
--   Quot Unfold: exists strict domain
-- statement:
--   The Quot Unfold construction uses the exists strict domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralTsumEnormNeTop.lean#L54-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralTsumEnormNeTop.lean#L54-L105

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

theorem GlobalTheory.CompanionTheory.QuotUnfold.exists_strict_domain [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (H : Subgroup G) [Countable H] [DiscreteTopology H] :
    ∃ D : Set G, MeasurableSet D ∧ ∀ g : G, ∃! h : H, (h : G) * g ∈ D := by sorry
