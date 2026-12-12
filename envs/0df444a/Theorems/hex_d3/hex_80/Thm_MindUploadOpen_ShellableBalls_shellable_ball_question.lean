-- Prove2me | Theorems.hex_d3.hex_80.Thm_MindUploadOpen_ShellableBalls_shellable_ball_question
-- name    : MindUploadOpen.ShellableBalls.shellable_ball_question
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T20:13:26.813006+00:00
-- url     : https://prove2.me/theorems/d380b6ac-eb5b-599f-91d5-8c25ae72da52
-- title:
--   Open: is a shellable simplicial ball convex-union representable?
-- statement:
--   The proposition is that every finite simplicial complex whose geometric realization is homeomorphic to a finite-dimensional closed ball and which is shellable has a convex-union realization in some finite-dimensional real space.
-- source:
--   R. Amzi Jeffs and Isabella Novik, Convex Union Representability and Convex Codes, arXiv:1808.03992v2 (2019-04-01), https://arxiv.org/html/1808.03992v2 . Question 10.4, shellable-ball branch. The affirmative statement is a proposed target for this open question, not an attributed established positive conjecture. The ball assumption is essential; known counterexamples for unrestricted shellable complexes do not resolve this branch. See also Jeffs PhD thesis (2021), Question 7.4.4, https://www.math.cmu.edu/~amzij/pdf/Amzi_Jeffs_Thesis.pdf .

import Definitions.hex_cf.hex_0f.Def_MOP_ShellableBalls

open MindUploadOpen.ConvexCodes
open MindUploadOpen.SimplicialLift
open MindUploadOpen.ConvexUnionGap
open MindUploadOpen.AlexanderUnion
open MindUploadOpen.ShellableBalls

theorem MindUploadOpen.ShellableBalls.shellable_ball_question
    (n : ℕ) (K : Code n) (hK : IsSimplicial K)
    (hball : IsBall K) (hshell : Shellable K) :
    ConvexUnionRepresentable K := by sorry
