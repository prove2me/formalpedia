-- Prove2me | Theorems.hex_af.hex_45.Thm_MetricSelfDualCompletion_Completion_Host_dual_good_realizer
-- name    : MetricSelfDualCompletion.Completion.Host.dual_good_realizer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:35:06.070538+00:00
-- url     : https://prove2.me/theorems/af4562a3-d60a-5f54-b9b6-e8c07c180fd6
-- title:
--   Explicit dual-good binary codes of every linear size (stack-machine form)
-- statement:
--   This is the construction half of Theorem 11, without encoding or decoding, made uniform in the target distance and stated for a tree-stack routine.
--
--   There are constants $\delta,c>0$ and a function $F$ on bit strings, computed by a stack-machine `Realizer` with polynomially bounded charge and output volume, with the following property. For every $\Delta\ge1$ there is a binary code $D\le\mathbb F_2^n$ with
--   $$\Delta\le\delta n,\qquad n\le c\,\Delta,\qquad d(D)\ge\delta n,\qquad d(D^\perp)\ge\delta n,$$
--   and on input $1^\Delta$ the routine outputs a row basis of $D$.
--
--   Such *dual-good* families of linear length are the input to Proposition 14, which turns them into self-dual codes and so yields the host codes of Proposition 7. The source obtains them from the algebraic-geometry codes of Shpilka (Matsumoto's self-dual AG codes on the Garcia–Stichtenoth tower over $\mathbb F_{64}$).
--
--   **Formalization Note** `Realizer`, `volume` and `time` are those of `OAI.ThreeMachine.StackCompiler`, as in `RuntimeBridge.realizer_polytime_of_volume_bound`. Distances use the platform predicate `HasMinDistAtLeast`, which bounds the weight of every nonzero codeword.
-- source:
--   STOC 2027 submission #5, §5, Theorem 11 (printed p. 10; Shpilka–Guruswami dual-good codes, construction part only) as used in the proof of Proposition 7 (printed p. 6)

import Mathlib
import Definitions.hex_b1.hex_47.Def_QAlgorithms_Defs_TensorCode
import Definitions.hex_1c.hex_7a.Def_OAIThreeMachineSched01
import Definitions.hex_93.hex_5e.Def_MetricSelfDualCompletion_Completion_Codes
import Definitions.hex_d3.hex_b8.Def_MetricSelfDualCompletion_Completion_Encoding

namespace MetricSelfDualCompletion.Completion.Host

open QAlgorithms OAI.ThreeMachine.StackCompiler

theorem dual_good_realizer :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧
    ∃ (F : List Bool → List Bool) (R : Realizer F),
      (∃ C d : ℕ, ∀ xs, volume (F xs) + R.time xs ≤ C * (volume xs + 1) ^ d) ∧
      ∀ Δ : ℕ, 1 ≤ Δ →
        ∃ (n : ℕ) (D : Submodule (ZMod 2) (Fin n → ZMod 2)),
          (Δ : ℝ) ≤ δ * n ∧ (n : ℝ) ≤ c * Δ ∧
          HasMinDistAtLeast D (δ * n) ∧ HasMinDistAtLeast (codeDual D) (δ * n) ∧
          ∃ (k : ℕ) (B : Fin k → Fin n → ZMod 2),
            IsRowBasis B D ∧ F (encNat Δ) = encMatrix B := by sorry

end MetricSelfDualCompletion.Completion.Host
