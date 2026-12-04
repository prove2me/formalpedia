-- Prove2me | Theorems.hex_c2.hex_54.Thm_GlobalTheory_CompanionTheory_OrbitCount_proj_lift
-- name    : GlobalTheory.CompanionTheory.OrbitCount.proj_lift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:57:17.964302+00:00
-- url     : https://prove2.me/theorems/c2546ad3-9f8d-5a41-9b72-cb61896e905d
-- title:
--   Orbit Count: proj lift
-- statement:
--   The Orbit Count construction uses the proj lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDiagonalDoubleCosets.lean#L241-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDiagonalDoubleCosets.lean#L241-L245

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_f7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDiagonalDoubleCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT PositivityTheory.Rg.BcB.G8.Fin
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OrbitCount
variable {H : Type} [Group H]
variable {Z L : Subgroup H} {Δ M : Subgroup (H × H)}

theorem GlobalTheory.CompanionTheory.OrbitCount.proj_lift (hΔ : ∀ g, g ∈ Δ ↔ g.1 = g.2 ∧ g.1 ∈ Z) (hM : ∀ g, g ∈ M ↔ g.1 ∈ L ∧ g.2 ∈ L)
    (q : DoubleCoset.Quotient (Z : Set H) (L : Set H)) (p : H ⧸ L) :
    proj Z L Δ M (lift Z L Δ M q p) = q := by sorry
