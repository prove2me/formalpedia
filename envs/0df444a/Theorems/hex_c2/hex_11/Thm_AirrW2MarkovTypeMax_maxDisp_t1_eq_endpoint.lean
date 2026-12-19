-- Prove2me | Theorems.hex_c2.hex_11.Thm_AirrW2MarkovTypeMax_maxDisp_t1_eq_endpoint
-- name    : AirrW2MarkovTypeMax.maxDisp_t1_eq_endpoint
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-18T18:43:37.923371+00:00
-- url     : https://prove2.me/theorems/c2117fc3-eb7c-573e-8e11-40869c716eab
-- title:
--   Maximal Equals Endpoint Displacement at Horizon $t = 1$
-- statement:
--   At $t = 1$, $\max_{0 \le k \le 1} d(f(X_k), f(X_0)) = d(f(X_1), f(X_0))$ identically.
--
--   **Formalization Note** Proved base milestone from AIRR.SCIENCE record [`ARR-2026-5M83FN6Y0E9VBRPV`](https://airr.science/papers/ARR-2026-5M83FN6Y0E9VBRPV/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-5M83FN6Y0E9VBRPV, https://airr.science/papers/ARR-2026-5M83FN6Y0E9VBRPV/

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_8e.hex_b7.Def_AirrW2MarkovTypeMax

open Finset
open AirrW2MarkovTypeMax

theorem AirrW2MarkovTypeMax.maxDisp_t1_eq_endpoint {m : ℕ} {X : Type} [MetricSpace X]
    (C : RevChain m) (f : Fin m → X) (p : ℝ) :
    maxDisp C f p 1 = endpointDisp C f p 1 := by sorry
