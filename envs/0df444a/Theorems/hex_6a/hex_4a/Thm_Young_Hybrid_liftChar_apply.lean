-- Prove2me | Theorems.hex_6a.hex_4a.Thm_Young_Hybrid_liftChar_apply
-- name    : Young.Hybrid.liftChar_apply
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:01.235004+00:00
-- url     : https://prove2.me/theorems/6a4a9647-5da2-5640-b31d-0b1569d573d2
-- title:
--   Lemma liftChar_apply (module CharDetect)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem liftChar_apply {k : ℕ} {x : Σ j : ℕ, DirichletCharacter ℂ j} (hx : x.1 ∣ k) (n : ℕ) :
--       liftChar k x n = if Nat.Coprime n k then x.2 n else 0
--   ```
--
--   It is used in the proofs of `Young.Hybrid.liftChar_apply_eq`, `Young.Hybrid.liftChar_apply_prime`, `Young.Hybrid.sum_primitive_mul_conj`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `CharDetect`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/CharDetect.lean#L72-L75

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset
open scoped ComplexConjugate
open Young
open Young.Hybrid

theorem Young.Hybrid.liftChar_apply {k : ℕ} {x : Σ j : ℕ, DirichletCharacter ℂ j} (hx : x.1 ∣ k) (n : ℕ) :
    liftChar k x n = if Nat.Coprime n k then x.2 n else 0 := by sorry
