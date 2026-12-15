-- Prove2me | Theorems.hex_b4.hex_f5.Thm_Young_Hybrid_norm_char_eq_one
-- name    : Young.Hybrid.norm_char_eq_one
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:02.81128+00:00
-- url     : https://prove2.me/theorems/b4f5026e-562a-5431-8a97-ba84458b7965
-- title:
--   Dirichlet characters have modulus one on units
-- statement:
--   If $\chi$ is a Dirichlet character modulo $q$ and $\gcd(n,q)=1$, then $|\chi(n)|=1$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `MonoN`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/MonoN.lean#L42-L45

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory
open Young
open Young.Hybrid

theorem Young.Hybrid.norm_char_eq_one {q : ℕ} (χ : DirichletCharacter ℂ q) {n : ℕ} (h : Nat.Coprime n q) :
    ‖χ n‖ = 1 := by sorry
