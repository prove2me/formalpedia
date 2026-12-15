-- Prove2me | Theorems.hex_6c.hex_7a.Thm_Young_Hybrid_hBound_all_of_prim
-- name    : Young.Hybrid.hBound_all_of_prim
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:07.543988+00:00
-- url     : https://prove2.me/theorems/6c7a4517-1516-5dd2-8ced-027362bd47a6
-- title:
--   From primitive characters to all characters (abstract bound)
-- statement:
--   Let $F(Q,k,T,N)\ge0$ be nondecreasing in $k$. If the hybrid bound holds with $F$ for the primitive selection, then it holds with $F$ for all characters.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Reduction`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Reduction.lean#L144-L186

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

theorem Young.Hybrid.hBound_all_of_prim {F : ℝ → ℕ → ℝ → ℝ → ℝ}
    (hF0 : ∀ Q k T N, 1 ≤ Q → 1 ≤ k → 1 ≤ T → 1 ≤ N → 0 ≤ F Q k T N)
    (hFm : ∀ Q j k T N, 1 ≤ Q → 1 ≤ j → j ≤ k → 1 ≤ T → 1 ≤ N → F Q j T N ≤ F Q k T N)
    (h : HBound primΘ F) : HBound allΘ F := by sorry
