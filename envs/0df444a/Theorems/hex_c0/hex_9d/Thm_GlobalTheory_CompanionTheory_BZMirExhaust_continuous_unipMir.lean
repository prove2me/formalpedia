-- Prove2me | Theorems.hex_c0.hex_9d.Thm_GlobalTheory_CompanionTheory_BZMirExhaust_continuous_unipMir
-- name    : GlobalTheory.CompanionTheory.BZMirExhaust.continuous_unipMir
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:45:04.218212+00:00
-- url     : https://prove2.me/theorems/c09d403d-5df5-56cf-8c4e-fce57c67dfd4
-- title:
--   BZMir Exhaust: continuous unip Mir
-- statement:
--   The BZMir Exhaust construction uses the continuous unip Mir property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicFiltrationExhaustive.lean#L62-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicFiltrationExhaustive.lean#L62-L73

import Mathlib
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_70.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicFiltrationExhaustive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix ValuativeRel GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.BZMir.Fun GlobalTheory.SplitWeil
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZMirExhaust
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.BZMirExhaust.continuous_unipMir (n : ℕ) :
    Continuous (fun v : Fin n → k => unipMir (k := k) n (Multiplicative.ofAdd v)) := by sorry
