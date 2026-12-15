-- Prove2me | Theorems.hex_9f.hex_94.Thm_Prove2MeLSolitaireLimitShapes_fixed_scale_counterexample
-- name    : Prove2MeLSolitaireLimitShapes.fixed_scale_counterexample
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T07:47:13.552883+00:00
-- url     : https://prove2.me/theorems/9f9445b6-b7e2-59cd-ab97-cc92ca660e81
-- title:
--   Conjecture 1 fails at the permitted constant scale
-- statement:
--   For every n≥3 use the first floor(n/2)+1 layers. The one-pile state of mass n is recurrent and the explicit stable reference has largest stable mass at most n. At scale one, its pointwise limiting heights are 3/4 on (0,1), 1/4 on [1,2), and zero thereafter. The one-pile limit has height one on (0,1) and zero thereafter. [Original source](https://combinatorialpress.com/article/ojac/vol15/192.pdf) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/l-solitaire-limit-shapes/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Solitaire/GeneralTheorem.lean)
-- source:
--   Eriksson–Jonsson–Sjöstrand, Conjecture 1 and Definitions 2–4, https://combinatorialpress.com/article/ojac/vol15/192.pdf

import Definitions.hex_72.hex_be.Def_Prove2MeLSolitaireLimitShapes

open Prove2MeLSolitaireLimitShapes

open scoped BigOperators

theorem Prove2MeLSolitaireLimitShapes.fixed_scale_counterexample :
    (∀ n : ℕ, 3 ≤ n → Recurrent (layers n) n [n] ∧ StableReference (layers n) n (reference n)) ∧
    ∀ x : ℝ, 0 < x →
      Filter.Tendsto (fun n : ℕ => profile 1 (reference n) x) Filter.atTop
        (nhds (if x < 1 then 3/4 else if x < 2 then 1/4 else 0)) ∧
      Filter.Tendsto (fun n : ℕ => profile 1 [n] x) Filter.atTop
        (nhds (if x < 1 then 1 else 0)) := by sorry
