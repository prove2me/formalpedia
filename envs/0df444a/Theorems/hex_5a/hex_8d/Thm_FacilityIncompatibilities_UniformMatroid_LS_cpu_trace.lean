-- Prove2me | Theorems.hex_5a.hex_8d.Thm_FacilityIncompatibilities_UniformMatroid_LS_cpu_trace
-- name    : FacilityIncompatibilities.UniformMatroid.LS.cpu_trace
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:49:43.103832+00:00
-- url     : https://prove2.me/theorems/5a8d0e0f-b35f-4d4d-a35d-1aed2d0e3add
-- title:
--   Polynomial trace of the local-search CPU
-- statement:
--   For all parameters $a,b,K_c$ there are polynomials $T,B$ such that for every input word $x$ and matroid $M$: if the macro machine started at `initFromInput a b Kc x` first reaches a done state after $N_d\le$ `Nmacro` steps, then the CPU `cpu a b Kc` interacting with the independence oracle of $M$ has a protocol trace from $00x$ of at most $T(|x|)$ oracle calls, all messages of size at most $B(|x|)$, whose output is the output word of that final state.
-- source:
--   Wu–Friggstad, Facility Location with Customer Incompatibilities (STOC 2027 submission #664), Theorem 3 (printed p.4) and §2–3; §1.2 (polynomial running time)

import Definitions.hex_8c.hex_83.Def_FacilityIncompatibilities_UniformMatroid_LSCpu
import Definitions.hex_c3.hex_10.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime
set_option autoImplicit false

open QAdvFew.PoQOracle.OTM.FiniteControl FacilityIncompatibilities.UniformMatroid

namespace FacilityIncompatibilities.UniformMatroid.LS

theorem cpu_trace (a b Kc : ℕ) : ∃ T B : Polynomial ℕ, ∀ (x : List Bool) {n : ℕ}
    (M : Matroid (Fin n)) (Nd : ℕ), Nd ≤ Nmacro (initFromInput a b Kc x).1 →
    (∀ k < Nd, isDone ((stepM M a b)^[k] (initFromInput a b Kc x)) = false) →
    isDone ((stepM M a b)^[Nd] (initFromInput a b Kc x)) = true →
    ∃ steps ≤ T.eval x.length, OracleDriver.Trace (cpu a b Kc) (indepOracle M) (B.eval x.length)
      (OracleDriver.shifted x) (outWord ((stepM M a b)^[Nd] (initFromInput a b Kc x))) steps := by sorry

end FacilityIncompatibilities.UniformMatroid.LS
