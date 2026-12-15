-- Prove2me | Theorems.hex_c4.hex_d1.Thm_Prove2MeNathansonSidon_unrestricted_lower_bound
-- name    : Prove2MeNathansonSidon.unrestricted_lower_bound
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:59.500695+00:00
-- url     : https://prove2.me/theorems/c4d1c3bd-d374-5078-b219-dc8c392210c9
-- title:
--   Uniform lower bound with multiplicity one
-- statement:
--   For any arity at least two and any vector of nonzero integer coefficients, the lower limit of F(N)/N raised to the reciprocal arity is bounded below by the reciprocal-arity power of the ratio of the largest and smallest absolute coefficients. Each output has multiplicity at most one. [Original source](https://arxiv.org/html/2104.12711v3#S6) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/nathanson-sidon-systems/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/nathanson-sidon-systems/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/nathanson-sidon-systems/FORMALIZATION.md)
-- source:
--   Melvyn Nathanson, The Bose–Chowla argument for Sidon sets, §6(i)–(iii), https://arxiv.org/html/2104.12711v3#S6

import Definitions.hex_5c.hex_b5.Def_Prove2MeNathansonSidon

open Prove2MeNathansonSidon

open scoped BigOperators

theorem Prove2MeNathansonSidon.unrestricted_lower_bound (h : ℕ) (_hh : 2 ≤ h) (c : Fin h → ℤ) (_hnz : ∀ i, c i ≠ 0) :
    Filter.liminf (fun N : ℕ => (maxSize c N : ℝ) / (N : ℝ) ^ (1/(h : ℝ))) Filter.atTop ≥
      ((sSup (Set.range fun i => ((c i).natAbs : ℝ))) /
        (sInf (Set.range fun i => ((c i).natAbs : ℝ)))) ^ (1/(h : ℝ)) := by sorry
