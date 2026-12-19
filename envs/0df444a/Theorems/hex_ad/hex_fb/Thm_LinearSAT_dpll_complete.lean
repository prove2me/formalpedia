-- Prove2me | Theorems.hex_ad.hex_fb.Thm_LinearSAT_dpll_complete
-- name    : LinearSAT.dpll_complete
-- status  : Proved
-- author  : @kaoru123XD
-- created : 2026-12-19T01:16:48.725232+00:00
-- url     : https://prove2.me/theorems/adfb10a5-a862-52b9-80f9-6e88f9eaa1a3
-- title:
--   Completeness of DPLL for consistent partial assignments
-- statement:
--   Let $G$ be a finite set of literals with no complementary pair. Let $D$ be any finite CNF, including the empty CNF. Then
--
--   $$
--   \big(\exists v,\ (\forall (i,b)\in G,\ v(i)=b)\land v\models D\big)
--   \ \lor\ (G\vdash D).
--   $$
--
--   The first alternative is a total Boolean assignment extending the assumptions and satisfying every clause. The second is a finite derivation using the five DPLL rules. The explicit disjunction gives a semantic specification for both possible outcomes of a decision procedure. It places no bound on the search tree.
-- source:
--   U. Berger, A. Lawrence, F. Nordvall Forsberg and M. Seisenberger, Extracting Verified Decision Procedures: DPLL and Resolution, LMCS 11(1:6), 2015, pp. 4–5, Definition 2.2 and Remark 3.1. https://lmcs.episciences.org/766/pdf#page=4 Theorem 3.3 (Completeness of DPLL), p. 5.

import Definitions.hex_48.hex_69.Def_LinearSAT_DPLL

open LinearSAT

theorem LinearSAT.dpll_complete (G : Clause) (D : CNF) (h : Consistent G) :
    Compatible G D ∨ Refutes G D := by sorry
