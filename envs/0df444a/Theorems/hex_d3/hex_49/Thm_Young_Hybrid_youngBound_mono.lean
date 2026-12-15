-- Prove2me | Theorems.hex_d3.hex_49.Thm_Young_Hybrid_youngBound_mono
-- name    : Young.Hybrid.youngBound_mono
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:04.712241+00:00
-- url     : https://prove2.me/theorems/d3493994-b95e-516c-8119-96c5f9d07b63
-- title:
--   Monotonicity of Young's bound in D
-- statement:
--   If YoungBound$(\Theta,Q,k,T,N,D)$ holds and $D\le D'$, then YoungBound$(\Theta,Q,k,T,N,D')$ holds.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Norm`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Norm.lean#L20-L21

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset
open Young
open Young.Hybrid
variable {Θ : ThetaSel} {Q T N D D' : ℝ} {k : ℕ}

theorem Young.Hybrid.youngBound_mono (h : YoungBound Θ Q k T N D) (hD : D ≤ D') : YoungBound Θ Q k T N D' := by sorry
