-- Prove2me | Theorems.hex_4c.hex_39.Thm_GlobalTheory_CompanionTheory_SuperHomot_clm_fst_eq
-- name    : GlobalTheory.CompanionTheory.SuperHomot.clm_fst_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:24:27.533118+00:00
-- url     : https://prove2.me/theorems/4c39bcaa-bfc8-572e-91ee-b0d6263f0960
-- title:
--   Super Homot: clm fst eq
-- statement:
--   The Super Homot construction uses the clm fst eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositiveConeHomotopy.lean#L190-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositiveConeHomotopy.lean#L190-L197

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_fc.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveConeHomotopy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SuperHomot
variable {I : Type} [Fintype I] [DecidableEq I]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

theorem GlobalTheory.CompanionTheory.SuperHomot.clm_fst_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : (I → ℝ) × (I → ℝ) →L[ℝ] E) (w : I → ℝ) :
    L (w, 0) = ∑ i, w i • L (Pi.single i 1, 0) := by sorry
