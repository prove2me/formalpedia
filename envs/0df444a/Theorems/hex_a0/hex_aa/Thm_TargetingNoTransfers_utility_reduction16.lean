-- Prove2me | Theorems.hex_a0.hex_aa.Thm_TargetingNoTransfers_utility_reduction16
-- name    : TargetingNoTransfers.utility_reduction16
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:44:56.420662+00:00
-- url     : https://prove2.me/theorems/a0aa905a-87a0-5d53-a1e8-95e3667a6608
-- title:
--   Utility formulation of Problem 1
-- statement:
--   Under the standing assumptions, let the pure option allocation clear supplies. Then
--
--   $$x_{\rm pure}\text{ solves Problem 1}\quad\Longleftrightarrow\quad U_{\rm pure}\text{ solves (16)}.$$
--
--   This equivalence expresses welfare and supplies through the indirect utility and its almost-everywhere implementation.
-- source:
--   F. Tokarski, Targeting Without Transfers, https://arxiv.org/pdf/2602.00487v7, Section 11.1, pp. 32–33, Proposition 6, Corollary 3, equations (15)–(17).

import Definitions.hex_16.hex_81.Def_TargetingNoTransfers_UtilitySpace
open TargetingNoTransfers MeasureTheory

theorem TargetingNoTransfers.utility_reduction16 {N : ℕ} (P : Primitives N) (hP : P.Standing) (q : Pt N) (x : Pt N → Pt N)
    (hx : IsPureOptionMech P.G P.s q x) :
    IsOptimal1 P.G P.lam P.s x ↔ Solves16 P q := by sorry
