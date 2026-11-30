-- Prove2me | Theorems.hex_4b.hex_d4.Thm_GlobalTheory_T_cartan_local_to_global
-- name    : GlobalTheory.T.cartan_local_to_global
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:18:57.725135+00:00
-- url     : https://prove2.me/theorems/4bd4c9a5-e743-5b11-b974-160c5fc73f68
-- title:
--   T: cartan local to global
-- statement:
--   The T construction uses the cartan local to global property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CartanLocalToGlobalStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CartanLocalToGlobalStatement.lean#L7-L8

import Mathlib
import Definitions.hex_97.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CartanLocalToGlobal
import Mathlib
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_d1.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CartanLocalToGlobalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cartan_local_to_global : ∀ {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)}, GlobalTheory.LinRed.IsLinRed G → ∀ U ∈ Matrix.unitaryGroup (Fin n) ℂ, (∀ᶠ g in 𝓝 (1 : Matrix (Fin n) (Fin n) ℂ), g ∈ G → ∃ k ∈ GlobalTheory.LinRed.maxCpt G, ∃ s ∈ G, g = k * s ∧ (Uᴴ * s * U).BlockTriangular id) → ∀ g ∈ G, ∃ k ∈ GlobalTheory.LinRed.maxCpt G, ∃ s ∈ G, g = k * s ∧ (Uᴴ * s * U).BlockTriangular id := by sorry
