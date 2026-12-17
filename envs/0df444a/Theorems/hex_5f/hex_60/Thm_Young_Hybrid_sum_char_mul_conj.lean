-- Prove2me | Theorems.hex_5f.hex_60.Thm_Young_Hybrid_sum_char_mul_conj
-- name    : Young.Hybrid.sum_char_mul_conj
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:47.404303+00:00
-- url     : https://prove2.me/theorems/5f6002f9-aebd-5bc3-92f5-e973d99d95a3
-- title:
--   Orthogonality
-- statement:
--   **Orthogonality**: $\sum _{\psi  mod m} \psi (u) \bar{\psi (v)} = \varphi (m)$ if $(v, m) = 1$ and $u ≡ v (mod m)$, and $0$ otherwise.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Orthogonality`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Orthogonality.lean#L33-L47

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
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset
open Young
open Young.Hybrid

theorem Young.Hybrid.sum_char_mul_conj {m : ℕ} [NeZero m] (u v : ℕ) :
    ∑ ψ : DirichletCharacter ℂ m, ψ u * (starRingEnd ℂ) (ψ v) =
      if Nat.Coprime v m ∧ (u : ZMod m) = v then (m.totient : ℂ) else 0 := by sorry
