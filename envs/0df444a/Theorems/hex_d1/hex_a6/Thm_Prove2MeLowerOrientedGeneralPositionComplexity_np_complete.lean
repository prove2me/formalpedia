-- Prove2me | Theorems.hex_d1.hex_a6.Thm_Prove2MeLowerOrientedGeneralPositionComplexity_np_complete
-- name    : Prove2MeLowerOrientedGeneralPositionComplexity.np_complete
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:56.592863+00:00
-- url     : https://prove2.me/theorems/d1a6ec68-e40e-5ae7-b7c0-145ebf665bf3
-- title:
--   General and planar bipartite two-leaf NP-completeness
-- statement:
--   The two languages are NP-complete under polynomial-time many-one reductions. The first accepts all graphs with a general-position-number-two orientation. The second requires in addition a planar bipartite graph with exactly two leaves and otherwise degree three. [Original source](https://arxiv.org/html/2604.15909v1#S5.Thmtheorem3) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/lower-oriented-general-position-np-hardness/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/lower-oriented-general-position-np-hardness/AUDIT.md)
-- source:
--   Chandran–Di Stefano–Erskine–Haritha–Thomas–Tuite, Conjecture 5.3, https://arxiv.org/html/2604.15909v1#S5.Thmtheorem3

import Definitions.hex_82.hex_e2.Def_Prove2MeLowerOrientedGeneralPositionComplexity

open Prove2MeLowerOrientedGeneralPositionComplexity

open scoped BigOperators

theorem Prove2MeLowerOrientedGeneralPositionComplexity.np_complete :
    NPComplete language ∧ NPComplete restrictedLanguage := by sorry
