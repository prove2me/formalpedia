-- Prove2me | Theorems.hex_63.hex_bf.Thm_Noncomputability_Advances_entropy_cut
-- name    : Noncomputability.Advances.entropy_cut
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:16:16.57293+00:00
-- url     : https://prove2.me/theorems/63bff7c3-31d1-5065-8f1b-95906fc86dce
-- title:
--   Strict upper bounds on regularized minimum output entropy are computably enumerable
-- statement:
--   The input consists of a channel's two dimensions, the exact real rational entries of its unnormalized Choi matrix and a rational threshold $r$. Let $h_n(N)$ be the minimum output entropy per use of $N^{\otimes n}$, measured in bits, allowing arbitrary joint inputs. Put $h_\infty(N)=\inf_{n\ge1}h_n(N)$.
--
--   There is a single algorithm whose acceptance on every valid input is equivalent to
--
--   $$
--   h_\infty(N)<r.
--   $$
--
--   The direction of this computably enumerable comparison is reversed relative to the three capacities.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section I, lines 102–150 and 178–204.

import Definitions.hex_e2.hex_6b.Def_NCModel
open Noncomputability

theorem Noncomputability.Advances.entropy_cut :
    ∃ p : MatrixCode × Fraction → Prop, REPred p ∧
      ∀ s T, Encodes s T → ∀ r : Fraction, p (s,r) ↔ T.hInf < r.val := by sorry
