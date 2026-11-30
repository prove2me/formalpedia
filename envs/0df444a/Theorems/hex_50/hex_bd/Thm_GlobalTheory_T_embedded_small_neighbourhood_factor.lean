-- Prove2me | Theorems.hex_50.hex_bd.Thm_GlobalTheory_T_embedded_small_neighbourhood_factor
-- name    : GlobalTheory.T.embedded_small_neighbourhood_factor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:53:46.881872+00:00
-- url     : https://prove2.me/theorems/50bd0a9f-dca9-5453-8a21-769cffb537b3
-- title:
--   T: embedded small neighbourhood factor
-- statement:
--   The T construction uses the embedded small neighbourhood factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EmbeddedSmallNeighbourhoodFactorStatement.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EmbeddedSmallNeighbourhoodFactorStatement.lean#L8-L11

import Mathlib
import Definitions.hex_b0.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EmbeddedSmallNeighbourhoodFactor
import Mathlib
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_8d.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EmbeddedSmallNeighbourhoodFactorStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.embedded_small_neighbourhood_factor : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (m j : ℕ), ∀ K' ∈ 𝓝 (1 : Mir k (m + j)), ∃ K ∈ 𝓝 (1 : Mir k (m + (j + 1))),
    ∀ x : Mir k (m + j), ∀ h ∈ MirabolicParabolic k m (j + 1), ∀ κ ∈ K, embedding₂ k (m + j) x = h * κ →
      ∃ h' ∈ MirabolicParabolic k m j, ∃ κ' ∈ K', x = h' * κ' := by sorry
