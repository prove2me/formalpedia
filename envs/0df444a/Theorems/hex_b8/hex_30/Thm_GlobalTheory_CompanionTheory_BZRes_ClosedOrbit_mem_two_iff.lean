-- Prove2me | Theorems.hex_b8.hex_30.Thm_GlobalTheory_CompanionTheory_BZRes_ClosedOrbit_mem_two_iff
-- name    : GlobalTheory.CompanionTheory.BZRes.ClosedOrbit.mem_two_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:50:58.668488+00:00
-- url     : https://prove2.me/theorems/b8309d21-96de-59b2-9352-57d730fcff72
-- title:
--   Closed Orbit: mem two iff
-- statement:
--   The Closed Orbit construction uses the mem two iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedDoubleCosetCriterion.lean#L16-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedDoubleCosetCriterion.lean#L16-L35

import Mathlib
import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EGPgTrueEqLastIff
import Definitions.hex_74.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedDoubleCosetCriterion
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZRes Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZRes GlobalTheory.CompanionTheory.BZRes.ClosedOrbit

theorem GlobalTheory.CompanionTheory.BZRes.ClosedOrbit.mem_two_iff {k : Type} [Field k] {r t N : ℕ} (h : r + t = N) (g : GL (Fin N) k) :
    g ∈ parab k (two (stdSum h)) ↔
      ∀ a b : Fin N, r ≤ (a : ℕ) → (b : ℕ) < r → (g : Matrix (Fin N) (Fin N) k) a b = 0 := by sorry
