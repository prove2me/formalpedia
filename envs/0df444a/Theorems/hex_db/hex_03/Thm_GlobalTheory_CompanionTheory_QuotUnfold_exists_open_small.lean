-- Prove2me | Theorems.hex_db.hex_03.Thm_GlobalTheory_CompanionTheory_QuotUnfold_exists_open_small
-- name    : GlobalTheory.CompanionTheory.QuotUnfold.exists_open_small
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:09:06.529975+00:00
-- url     : https://prove2.me/theorems/db037699-f2be-5aaf-b6aa-ce2cd05fd988
-- title:
--   Quot Unfold: exists open small
-- statement:
--   The Quot Unfold construction uses the exists open small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralTsumEnormNeTop.lean#L17-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralTsumEnormNeTop.lean#L17-L30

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

theorem GlobalTheory.CompanionTheory.QuotUnfold.exists_open_small (H : Subgroup G) [DiscreteTopology H] :
    ∃ W : Set G, IsOpen W ∧ (1 : G) ∈ W ∧ ∀ a ∈ W, ∀ b ∈ W, a * b⁻¹ ∈ H → a = b := by sorry
