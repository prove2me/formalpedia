-- Prove2me | Theorems.hex_90.hex_e4.Thm_Young_Hybrid_norm_eitPair
-- name    : Young.Hybrid.norm_eitPair
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:21:22.674498+00:00
-- url     : https://prove2.me/theorems/90e498fe-2ba5-5d3f-819f-5311ced67923
-- title:
--   Lemma norm_eitPair (module ShiftT)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem norm_eitPair (c : ℝ) (x : ℕ × ℕ) : ‖eitPair c x‖ = 1
--   ```
--
--   It is used in the proofs of `Young.Hybrid.exists_family_kernel_bound`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `ShiftT`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/ShiftT.lean#L28-L29

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory
open Young
open Young.Hybrid

theorem Young.Hybrid.norm_eitPair (c : ℝ) (x : ℕ × ℕ) : ‖eitPair c x‖ = 1 := by sorry
