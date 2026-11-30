-- Prove2me | Theorems.hex_c4.hex_15.Thm_GlobalTheory_T_continuous_unitary_root_map
-- name    : GlobalTheory.T.continuous_unitary_root_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:03:24.227137+00:00
-- url     : https://prove2.me/theorems/c415b788-86fc-5d41-8671-71b3d8e86157
-- title:
--   T: continuous unitary root map
-- statement:
--   The T construction uses the continuous unitary root map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousUnitaryRootMapStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousUnitaryRootMapStatement.lean#L8-L9

import Mathlib
import Definitions.hex_a1.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousUnitaryRootMap
import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
import Definitions.hex_fb.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousUnitaryRootMapStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SwapRoot
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.continuous_unitary_root_map : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] (ϖ : L) (σ : L →+* L) (q n : ℕ) (hU : IsUnramInv ϖ σ q) (a : ℕ) (h : 2 * (a + 2) ≤ n), Continuous (uR σ hU.1 a h : L → GU σ n) := by sorry
