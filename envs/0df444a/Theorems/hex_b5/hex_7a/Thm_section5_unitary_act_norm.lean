-- Prove2me | Theorems.hex_b5.hex_7a.Thm_section5_unitary_act_norm
-- name    : section5_unitary_act_norm
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:20:31.55162+00:00
-- url     : https://prove2.me/theorems/b57a9811-1077-5675-8d7f-3f9fe7add95c
-- title:
--   Unitary action preserves the Euclidean vector norm
-- statement:
--   Let $I$ be a finite index set, let $U\in\mathbb C^{I\times I}$ be unitary, and let $x\in\mathbb C^I$ carry the Euclidean norm. The project matrix action satisfies
--   $$\|\operatorname{act}(U,x)\|_2=\|x\|_2.$$
--
--   This norm-preservation lemma supports the pure-state distance and coordinate transport arguments.
-- source:
--   Local Lean source: `Solutions/Section5PureDistance.lean`, lines 16–32 (module `Solutions.Section5PureDistance`). Local analytic, algebraic, or measurement-law support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2); Haar moment and TPE conventions follow the BHH16 framework (https://arxiv.org/pdf/1208.0692v4).

import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
set_option autoImplicit false
open QAlgorithms
open scoped MatrixOrder ComplexOrder

theorem section5_unitary_act_norm {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (x : EuclideanSpace ℂ ι) : ‖act U x‖ = ‖x‖ := by sorry
