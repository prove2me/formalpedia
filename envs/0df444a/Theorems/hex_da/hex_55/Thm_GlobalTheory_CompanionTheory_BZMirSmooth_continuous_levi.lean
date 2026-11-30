-- Prove2me | Theorems.hex_da.hex_55.Thm_GlobalTheory_CompanionTheory_BZMirSmooth_continuous_levi
-- name    : GlobalTheory.CompanionTheory.BZMirSmooth.continuous_levi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:53:31.766765+00:00
-- url     : https://prove2.me/theorems/da5585a3-e1b1-42bb-91f5-4897c507036a
-- title:
--   BZMir Smooth: continuous levi
-- statement:
--   The BZMir Smooth construction uses the continuous levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothPhiMinus.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothPhiMinus.lean#L46-L47

import Mathlib
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Definitions.hex_cb.hex_aa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsSmoothTwAct
import Definitions.hex_61.hex_2d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_VectorStabilizer
import Definitions.hex_3c.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPhiMinus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.BZMir.Fun
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZMirSmooth
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.BZMirSmooth.continuous_levi (n : ℕ) : Continuous (levi k n) := by sorry
