-- Prove2me | Theorems.hex_7d.hex_26.Thm_Noncomputability_Advances_exact_cuts
-- name    : Noncomputability.Advances.exact_cuts
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:15:04.346224+00:00
-- url     : https://prove2.me/theorems/7d26187e-5576-5f20-9aaf-9b7d85c00d40
-- title:
--   Computably enumerable strict threshold sets on all matrix codes
-- statement:
--   Let $s$ range over arbitrary proposed real rational Choi descriptions, including their declared dimensions, and let $r$ range over rational thresholds. Write $s\sim N$ when $s$ exactly describes a channel $N$. Denote its regularized quantum, private and classical capacities by $Q,P,C$ and its regularized minimum output entropy by $h_\infty$, all in bits per use.
--
--   Each of the following four sets is computably enumerable.
--
--   $$
--   \begin{aligned}
--   &\{(s,r)\mid \exists N,\ s\sim N,\ r<F(N)\}
--   &&\text{for each } F\in\{Q,P,C\},\\
--   &\{(s,r)\mid \exists N,\ s\sim N,\ h_\infty(N)<r\}.
--   \end{aligned}
--   $$
--
--   Every malformed matrix code is excluded, independently of the threshold.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section I, lines 102–150 and 178–204.

import Definitions.hex_e2.hex_6b.Def_NCModel
open Noncomputability

theorem Noncomputability.Advances.exact_cuts :
    REPred (fun z : MatrixCode × Fraction => ∃ T, Encodes z.1 T ∧ z.2.val < T.Q) ∧
    REPred (fun z : MatrixCode × Fraction => ∃ T, Encodes z.1 T ∧ z.2.val < T.P) ∧
    REPred (fun z : MatrixCode × Fraction => ∃ T, Encodes z.1 T ∧ z.2.val < T.C) ∧
    REPred (fun z : MatrixCode × Fraction => ∃ T, Encodes z.1 T ∧ T.hInf < z.2.val) := by sorry
