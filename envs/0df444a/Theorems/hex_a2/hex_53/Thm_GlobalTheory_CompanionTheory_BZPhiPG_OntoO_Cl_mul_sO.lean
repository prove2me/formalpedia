-- Prove2me | Theorems.hex_a2.hex_53.Thm_GlobalTheory_CompanionTheory_BZPhiPG_OntoO_Cl_mul_sO
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.OntoO.Cl_mul_sO
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:56:32.520403+00:00
-- url     : https://prove2.me/theorems/a253e164-5aa5-4ab3-b11e-48fa6d12461b
-- title:
--   Onto O: Cl mul s O
-- statement:
--   The Onto O construction uses the Cl mul s O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedCellRightStable.lean#L34-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedCellRightStable.lean#L34-L47

import Mathlib
import Definitions.hex_5d.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsBump
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_31.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedCellRightStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.OntoO Topology
open scoped TensorProduct

theorem GlobalTheory.CompanionTheory.BZPhiPG.OntoO.Cl_mul_sO (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (i t : ℕ) :
    ∀ p ∈ Cl k i t, ∀ m, p * sO k i t m ∈ Cl k i t := by sorry
