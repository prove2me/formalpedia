-- Prove2me | Theorems.hex_af.hex_46.Thm_Young_Hybrid_deltaPrimeBound_mono
-- name    : Young.Hybrid.deltaPrimeBound_mono
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:18.988635+00:00
-- url     : https://prove2.me/theorems/af464cc9-e050-5953-8a81-22167ea141d0
-- title:
--   Monotonicity of the Delta-prime bound
-- statement:
--   If $\Delta'(Q,k,T,N)\le D$ holds (in the sense of the predicate DeltaPrimeBound) and $D\le D'$, then it holds with $D'$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Bootstrap`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Bootstrap.lean#L41-L44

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
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset Real
open Young
open Young.Hybrid

theorem Young.Hybrid.deltaPrimeBound_mono {Q T N D D' : ℝ} {k : ℕ} (h : DeltaPrimeBound Q k T N D)
    (hD : D ≤ D') : DeltaPrimeBound Q k T N D' := by sorry
