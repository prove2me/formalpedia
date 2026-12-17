-- Prove2me | Theorems.hex_9a.hex_0e.Thm_Young_Hybrid_sum_norm_boxCut_sq
-- name    : Young.Hybrid.sum_norm_boxCut_sq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:21:11.545961+00:00
-- url     : https://prove2.me/theorems/9a0ea84c-0450-51e0-bfc0-90e24ed5389a
-- title:
--   Lemma sum_norm_boxCut_sq (module SInftyBox)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem sum_norm_boxCut_sq {N : ℝ} (α : ℕ × ℕ → ℂ) :
--       ∑ a ∈ range (Nat.log 2 ⌊N⌋₊ + 1), ∑ b ∈ range (Nat.log 2 ⌊N⌋₊ + 1),
--         ∑ p ∈ pairs N, ‖boxCut a b α p‖ ^ 2 = ∑ p ∈ pairs N, ‖α p‖ ^ 2
--   ```
--
--   It is used in the proofs of `Young.Hybrid.exists_smooth_core`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `SInftyBox`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/SInftyBox.lean#L66-L75

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_8f.hex_1a.Def_Young_Hybrid_SInftyBox
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory
open Young
open Young.Hybrid

theorem Young.Hybrid.sum_norm_boxCut_sq {N : ℝ} (α : ℕ × ℕ → ℂ) :
    ∑ a ∈ range (Nat.log 2 ⌊N⌋₊ + 1), ∑ b ∈ range (Nat.log 2 ⌊N⌋₊ + 1),
      ∑ p ∈ pairs N, ‖boxCut a b α p‖ ^ 2 = ∑ p ∈ pairs N, ‖α p‖ ^ 2 := by sorry
