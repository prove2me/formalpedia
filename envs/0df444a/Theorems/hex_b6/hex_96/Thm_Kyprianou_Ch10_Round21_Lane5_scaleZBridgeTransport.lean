-- Prove2me | Theorems.hex_b6.hex_96.Thm_Kyprianou_Ch10_Round21_Lane5_scaleZBridgeTransport
-- name    : Kyprianou.Ch10.Round21.Lane5.scaleZBridgeTransport
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-08T03:29:57.736745+00:00
-- url     : https://prove2.me/theorems/b69666fa-0dda-5d0c-81c6-5aff03d221cf
-- title:
--   Chapter 10 scale function Z^(q): lower bound 1 and continuity, transported from Chapter 9
-- statement:
--   Let $q \ge 0$ and let $W : \mathbb{R}_{\ge 0} \to \mathbb{R}$ be continuous and nonnegative. Then the Chapter 10 scale companion $Z^{(q)}(x) = 1 + q\int_{[0,x]} W$ satisfies $Z^{(q)}(x) \ge 1$ for every $x$, and $x \mapsto Z^{(q)}(x)$ is continuous. Both facts transport from the Chapter 9 donor sourceRussianScaleZBasicV1 along the definitional bridge Def_Kyprianou_Ch10_ScaleZBridge, which identifies the Chapter 10 $Z^{(q)}$ with the Chapter 9 $Z^{(q)}$ of the zero-extended scale function.
-- source:
--   Kyprianou (2006), Chapters 9-10 scale functions; bridge Def_Kyprianou_Ch10_ScaleZBridge, donor Kyprianou.Ch09.B1.sourceRussianScaleZBasicV1 (934065b5). Prove2Me Round 21, Lane 5.

import Definitions.hex_f7.hex_b1.Def_Kyprianou_Ch10_ScaleZBridge
import Theorems.hex_93.hex_40.Thm_Kyprianou_Ch09_B1_sourceRussianScaleZBasicV1

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal ENNReal

theorem Kyprianou.Ch10.Round21.Lane5.scaleZBridgeTransport
    (q : Kyprianou.Ch10.Time) (W : Kyprianou.Ch10.Time → ℝ)
    (hWcont : Continuous W) (hWnn : ∀ x, 0 ≤ W x) :
    (∀ x, 1 ≤ Kyprianou.Ch10.StageD.scaleZ q W x) ∧
      Continuous (fun x : Kyprianou.Ch10.Time => Kyprianou.Ch10.StageD.scaleZ q W x) := by
  sorry
