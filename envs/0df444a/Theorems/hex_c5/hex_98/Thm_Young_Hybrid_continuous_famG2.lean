-- Prove2me | Theorems.hex_c5.hex_98.Thm_Young_Hybrid_continuous_famG2
-- name    : Young.Hybrid.continuous_famG2
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:57.847065+00:00
-- url     : https://prove2.me/theorems/c5988d21-b9a7-52d4-8de7-a526ce5c3e85
-- title:
--   Continuity of the two-variable family sum
-- statement:
--   For fixed $Q,k,N$ and coefficients $\alpha$, the function $t\mapsto G_2(Q,k,N,\alpha;t)$ is continuous.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Delta2`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Delta2.lean#L50-L54

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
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

open Finset MeasureTheory
open Young
open Young.Hybrid

theorem Young.Hybrid.continuous_famG2 (Q : ℝ) (k : ℕ) (N : ℝ) (α : ℕ × ℕ → ℂ) :
    Continuous (famG2 Q k N α) := by sorry
