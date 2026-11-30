-- Prove2me | Theorems.hex_53.hex_99.Thm_GlobalTheory_CompanionTheory_BZMirSmooth_smPhiMinus
-- name    : GlobalTheory.CompanionTheory.BZMirSmooth.smPhiMinus
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:46:08.975142+00:00
-- url     : https://prove2.me/theorems/5399e0eb-16d5-5dc0-af69-dc856731b00f
-- title:
--   BZMir Smooth: sm Phi Minus
-- statement:
--   The BZMir Smooth construction uses the sm Phi Minus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothPhiMinus.lean#L49-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothPhiMinus.lean#L49-L53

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

theorem GlobalTheory.CompanionTheory.BZMirSmooth.smPhiMinus (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    SmPhiMinus k := by sorry
