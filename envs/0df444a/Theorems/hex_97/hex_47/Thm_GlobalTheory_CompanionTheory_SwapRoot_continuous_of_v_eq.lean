-- Prove2me | Theorems.hex_97.hex_47.Thm_GlobalTheory_CompanionTheory_SwapRoot_continuous_of_v_eq
-- name    : GlobalTheory.CompanionTheory.SwapRoot.continuous_of_v_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:25:25.908197+00:00
-- url     : https://prove2.me/theorems/9747c96e-f9e4-5094-9974-29d5daa80e7d
-- title:
--   Swap Root: continuous of v eq
-- statement:
--   The Swap Root construction uses the continuous of v eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousUnitaryRootMap.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousUnitaryRootMap.lean#L15-L20

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
import Definitions.hex_a1.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousUnitaryRootMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SwapRoot
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwapRoot
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}

theorem GlobalTheory.CompanionTheory.SwapRoot.continuous_of_v_eq (σ : L →+* L) (hv : ∀ x, Valued.v (σ x) = Valued.v x) : Continuous σ := by sorry
