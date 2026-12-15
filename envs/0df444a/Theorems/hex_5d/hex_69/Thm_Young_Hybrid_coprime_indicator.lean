-- Prove2me | Theorems.hex_5d.hex_69.Thm_Young_Hybrid_coprime_indicator
-- name    : Young.Hybrid.coprime_indicator
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:01.983003+00:00
-- url     : https://prove2.me/theorems/5d69feb1-d20b-5f8c-8dbc-478124903a8a
-- title:
--   Moebius detection of coprimality
-- statement:
--   Möbius detection of $(m, n) = 1$, with $e$ running over $0 \le  e \le  B$, $1 \le  m \le  B$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Lemma54`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Lemma54.lean#L41-L61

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

open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open Young
open Young.Hybrid
open scoped Classical

theorem Young.Hybrid.coprime_indicator {m n B : ℕ} (hm : 1 ≤ m) (hmB : m ≤ B) :
    ∑ e ∈ range (B + 1), (μ e : ℂ) * ((if e ∣ m then 1 else 0) * (if e ∣ n then 1 else 0)) =
      if Nat.Coprime m n then 1 else 0 := by sorry
