-- Prove2me | Theorems.hex_89.hex_6b.Thm_GlobalTheory_CompanionTheory_DualHol_TemperedBoundGL2_span
-- name    : GlobalTheory.CompanionTheory.DualHol.TemperedBoundGL2.span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:48:02.174406+00:00
-- url     : https://prove2.me/theorems/896bfbbd-5076-5911-9f10-925558786ff9
-- title:
--   Tempered Bound GL2: span
-- statement:
--   The Tempered Bound GL2 construction uses the span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TemperedBoundGL2.lean#L89-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TemperedBoundGL2.lean#L89-L95

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DualHol
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.DualHol.TemperedBoundGL2.span {S : Set (GL (Fin 2) F → ℂ)} (h : ∀ W ∈ S, TemperedBoundGL2 W) {W : GL (Fin 2) F → ℂ}
    (hW : W ∈ Submodule.span ℂ S) : TemperedBoundGL2 W := by sorry
