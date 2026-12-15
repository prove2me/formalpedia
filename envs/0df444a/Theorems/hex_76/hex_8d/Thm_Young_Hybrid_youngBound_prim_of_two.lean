-- Prove2me | Theorems.hex_76.hex_8d.Thm_Young_Hybrid_youngBound_prim_of_two
-- name    : Young.Hybrid.youngBound_prim_of_two
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:58.00461+00:00
-- url     : https://prove2.me/theorems/768d00a3-f07c-58e1-af17-abc6a229d6f2
-- title:
--   Delta_prim is at most Delta_2
-- statement:
--   **$\Delta _prim \le  \Delta _2$.**
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Delta2`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Delta2.lean#L124-L131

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

theorem Young.Hybrid.youngBound_prim_of_two {Q T N D : ℝ} {k : ℕ} (hk : 1 ≤ k) (h : YoungBound2 Q k T N D) :
    YoungBound primΘ Q k T N D := by sorry
