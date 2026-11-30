-- Prove2me | Theorems.hex_89.hex_73.Thm_GlobalTheory_CompanionTheory_LeibPhi_continuous_iotaM
-- name    : GlobalTheory.CompanionTheory.LeibPhi.continuous_iotaM
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:38:30.802476+00:00
-- url     : https://prove2.me/theorems/897367c0-24e7-5e47-8a47-e6535cd140b1
-- title:
--   Leib Phi: continuous iota M
-- statement:
--   The Leib Phi construction uses the continuous iota M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousMirabolicEmbedding.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousMirabolicEmbedding.lean#L20-L24

import Mathlib
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_3b.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMirabolicEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibPhi Topology
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibPhi

theorem GlobalTheory.CompanionTheory.LeibPhi.continuous_iotaM : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ), Continuous (embedding₂ k n) := by sorry
