-- Prove2me | Theorems.hex_72.hex_f1.Thm_Young_Hybrid_changeLevel_apply_nat
-- name    : Young.Hybrid.changeLevel_apply_nat
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:29.207335+00:00
-- url     : https://prove2.me/theorems/72f11748-52e7-5622-b62c-672206f89599
-- title:
--   Lemma changeLevel_apply_nat (module Reduction)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem changeLevel_apply_nat {j k : ℕ} (h : j ∣ k) (ψ : DirichletCharacter ℂ j) (n : ℕ) :
--       DirichletCharacter.changeLevel h ψ n = if Nat.Coprime n k then ψ n else 0
--   ```
--
--   It is used in the proofs of `Young.Hybrid.liftChar_apply`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Reduction`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Reduction.lean#L31-L38

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory Real
open Young
open Young.Hybrid

theorem Young.Hybrid.changeLevel_apply_nat {j k : ℕ} (h : j ∣ k) (ψ : DirichletCharacter ℂ j) (n : ℕ) :
    DirichletCharacter.changeLevel h ψ n = if Nat.Coprime n k then ψ n else 0 := by sorry
