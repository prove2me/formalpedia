-- Prove2me | Theorems.hex_d6.hex_29.Thm_MinSharing_scan_candidate
-- name    : MinSharing.scan_candidate
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-12T01:25:23.33034+00:00
-- url     : https://prove2.me/theorems/d629d48b-dbe8-50c0-8841-cfcb5021f052
-- title:
--   Quadratic-time evaluation and fair witness recovery for one pair code
-- statement:
--   For fixed $n\ge2$, fairness $F$ and sharing budget $b$, a candidate can be assigned a natural score with a corresponding output allocation. Any score at most $b$ is the candidate sharing count, and certifies a feasible fair output supported inside an fPO support of that count. Conversely every fPO graph with at most $b$ sharings containing the support of a feasible fair allocation receives its actual sharing count.
--
--   When the graph is given by pair thresholds and ternary fractions, both the score and a requested share have cost
--   $$O(1+m^2)$$
--   in the scan calculus, assuming the valuation input layout, size access in linear time, and code parameters and queried column computable within quadratic time. The output row is fixed for each query routine.
--
--   This isolates the evaluation step of the minimum-sharing search, independently of the iteration order over codes.
-- source:
--   Sandomirskiy and Segal-Halevi, Efficient Fair Division with Minimal Sharing, https://arxiv.org/pdf/1908.01669v3, pp.14 and 16–18, proof of Theorem 3.6(a) and Lemmas 3.8–3.9. Auxiliary evaluation bound for a simultaneous pair encoding with explicit pointer access costs.

import Definitions.hex_fa.hex_43.Def_MinSharing_Candidate
import Definitions.hex_68.hex_8f.Def_MinSharing_PairCode

set_option autoImplicit false

namespace MinSharing
open Scan PairCode CompetitiveChores.RichFamily

theorem scan_candidate (n : ℕ) (hn : 2 ≤ n) (F : Fairness) (b : ℕ) :
    ∃ (score : Candidate n → ℕ) (z : ∀ d : Candidate n, Fin n → Fin d.m → ℝ),
      (∀ d, score d ≤ b → score d = d.shares ∧ d.fair F (z d) ∧
        ∃ y, IsParetoOptimal d.v y ∧ numSharings y = d.shares ∧
          consumptionGraph (z d) ⊆ consumptionGraph y) ∧
      (∀ (d : Candidate n) y u, IsParetoOptimal d.v y → numSharings y ≤ b →
        (∀ i j, 0 < y i j ↔ d.G i j) → IsFeasible u → IsFair F d.v u →
        consumptionGraph u ⊆ consumptionGraph y → score d = numSharings y) ∧
      ∀ {X L : Type} (S : Source X L) (D : X → Candidate n)
        (t c : X → Pair n → ℝ),
        (∀ x i j, (D x).G i j ↔ ∀ p, permits (D x).v p (t x p) (c x p) i j) →
        Can S (fun x => (D x).m) (fun x => ((D x).m : ℝ)) →
        (∀ x (i : Fin n) (j : Fin (D x).m), S.mem x (2 + i.val * (D x).m + j.val) = (D x).v i j) →
        (∀ p, Can S (fun x => (D x).m ^ 2) (fun x => t x p)) →
        (∀ p, Can S (fun x => (D x).m ^ 2) (fun x => c x p)) →
        Can S (fun x => (D x).m ^ 2) (fun x => (score (D x) : ℝ)) ∧
        ∀ (i : Fin n) (j : ∀ x, Fin (D x).m),
          Can S (fun x => (D x).m ^ 2) (fun x => ((j x).val : ℝ)) →
          Can S (fun x => (D x).m ^ 2) (fun x => z (D x) i (j x)) := by sorry

end MinSharing
