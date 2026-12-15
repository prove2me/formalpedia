-- Prove2me | Theorems.hex_b7.hex_92.Thm_Young_Hybrid_youngBound_iff
-- name    : Young.Hybrid.youngBound_iff
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:59.361909+00:00
-- url     : https://prove2.me/theorems/b792e2d7-18c3-5180-acd3-f89352f53308
-- title:
--   Young's bound as a generic family bound
-- statement:
--   The bound YoungBound$(\Theta,Q,k,T,N,D)$ is equivalent to the generic bound GenBound for the moduli $q\in(Q/2,Q]$ coprime to $k$ with coefficients $\lambda_K(\Theta,k)$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Duality`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Duality.lean#L147-L150

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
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
variable {k : ℕ}

theorem Young.Hybrid.youngBound_iff {Θ : ThetaSel} {Q : ℝ} {T N D : ℝ} :
    YoungBound Θ Q k T N D ↔ GenBound (moduli Q k) k T N (lamK Θ k) D := by sorry
