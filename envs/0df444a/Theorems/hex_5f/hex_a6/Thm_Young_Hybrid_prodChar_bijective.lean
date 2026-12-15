-- Prove2me | Theorems.hex_5f.hex_a6.Thm_Young_Hybrid_prodChar_bijective
-- name    : Young.Hybrid.prodChar_bijective
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:13.919221+00:00
-- url     : https://prove2.me/theorems/5fa6dcf3-e4bd-599b-b54e-db3c18e795d1
-- title:
--   Product of characters to coprime moduli is a bijection
-- statement:
--   For coprime levels, $(\chi , \psi ) \mapsto  \chi \psi $ is a bijection onto the characters mod $qp$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `CharDecomp`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/CharDecomp.lean#L23-L34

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
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset
open Young
open Young.Hybrid

theorem Young.Hybrid.prodChar_bijective {q p : ℕ} [NeZero q] [NeZero p] (hqp : Nat.Coprime q p) :
    Function.Bijective (fun y : DirichletCharacter ℂ q × DirichletCharacter ℂ p ↦
      prodChar y.1 y.2) := by sorry
