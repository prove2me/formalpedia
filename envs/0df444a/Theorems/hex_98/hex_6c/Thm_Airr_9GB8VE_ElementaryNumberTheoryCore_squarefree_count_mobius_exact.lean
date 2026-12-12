-- Prove2me | Theorems.hex_98.hex_6c.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_squarefree_count_mobius_exact
-- name    : Airr_9GB8VE.ElementaryNumberTheoryCore.squarefree_count_mobius_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:53:31.044683+00:00
-- url     : https://prove2.me/theorems/986c107e-36c7-5765-8d75-d631a958f108
-- title:
--   Squarefree count mobius exact: Theorem D7 (Exact Squarefree Counting Identity): For every `N : Nat`,
-- statement:
--   Theorem D7 (Exact Squarefree Counting Identity): For every `N : Nat`,
--       `Q(N) = ∑_{d=1}^{⌊√N⌋} μ(d) * ⌊N / d^2⌋`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9GB8VE.ElementaryNumberTheoryCore.squarefree_count_mobius_exact` from `lean/ElementaryNumberTheoryCore.lean` (`ARR-2026-4TDCQEMJQ19GB8VE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic", AIRR.SCIENCE record ARR-2026-4TDCQEMJQ19GB8VE, https://airr.science/papers/ARR-2026-4TDCQEMJQ19GB8VE/ (DOI: 10.5281/zenodo.24658512) — lean/ElementaryNumberTheoryCore.lean#L2525-L2589

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem Airr_9GB8VE.ElementaryNumberTheoryCore.squarefree_count_mobius_exact (N : Nat) :
    (squarefreeCount N : Int) =
    sum1ToInt (fun d => mobius d * ((N / (d * d) : Nat) : Int)) (Nat.sqrt N) := by sorry
