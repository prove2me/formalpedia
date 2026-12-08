-- Prove2me | Theorems.hex_59.hex_63.Thm_collatz_counterexamples_have_frequent_visits_to_thirty_residues_mod6561
-- name    : collatz_counterexamples_have_frequent_visits_to_thirty_residues_mod6561
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T19:50:55.209478+00:00
-- url     : https://prove2.me/theorems/59635cc1-d95d-5c9a-b63f-1d5e12befed8
-- title:
--   Collatz counterexamples would visit 30 residue classes with positive lower frequency
-- statement:
--   Suppose the ordinary Collatz orbit from $n>0$ avoids $1$. Among the first $T$ positive shortcut iterates, let $V$ count the visits to the 29 displayed residue classes modulo $6561$ or the additional class $-1$ modulo $6561$. Then $\lfloor T/145\rfloor\le 8V+\lfloor\log_2(2n)\rfloor$. In particular, the lower proportion of visits to these 30 classes is at least $1/1160$.
-- source:
--   Quantitative refinement of the residue certificate at https://prove2.me/theorems/d2896080-b466-507f-b7e1-3b8f038e7841.

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

theorem collatz_counterexamples_have_frequent_visits_to_thirty_residues_mod6561 (n T : ℕ) (hn : 0 < n)
    (havoid : ∀ k : ℕ, collatzStep^[k] n ≠ 1) :
    let step : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3*x+1) / 2
    let markedResidues : List ℕ := [182, 263, 506, 668, 911, 992, 1154, 1640, 2180,
      2369, 2450, 2693, 2855, 3098, 3179, 3584, 3827, 4070, 4313, 4556, 5042,
      5285, 5366, 5528, 5609, 6014, 6095, 6500, 6554]
    T / 145 ≤ 8 * ((Finset.range T).filter (fun i =>
      step^[i+1] n % 6561 ∈ markedResidues ∨ step^[i+1] n % 6561 = 6560)).card
      + (2*n).log2 := by sorry
