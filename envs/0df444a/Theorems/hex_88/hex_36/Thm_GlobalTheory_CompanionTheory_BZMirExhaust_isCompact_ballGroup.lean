-- Prove2me | Theorems.hex_88.hex_36.Thm_GlobalTheory_CompanionTheory_BZMirExhaust_isCompact_ballGroup
-- name    : GlobalTheory.CompanionTheory.BZMirExhaust.isCompact_ballGroup
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:45:11.675548+00:00
-- url     : https://prove2.me/theorems/88367124-ca7c-5c0d-9799-fd15d146a529
-- title:
--   BZMir Exhaust: is Compact ball Group
-- statement:
--   The BZMir Exhaust construction uses the is Compact ball Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicFiltrationExhaustive.lean#L93-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicFiltrationExhaustive.lean#L93-L96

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

theorem GlobalTheory.CompanionTheory.BZMirExhaust.isCompact_ballGroup (n : ℕ) (s : kˣ) : IsCompact (ballGroup (k := k) n s : Set (Mir k n)) := by sorry
