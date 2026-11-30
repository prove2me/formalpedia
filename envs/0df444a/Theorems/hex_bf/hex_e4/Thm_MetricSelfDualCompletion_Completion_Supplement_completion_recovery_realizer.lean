-- Prove2me | Theorems.hex_bf.hex_e4.Thm_MetricSelfDualCompletion_Completion_Supplement_completion_recovery_realizer
-- name    : MetricSelfDualCompletion.Completion.Supplement.completion_recovery_realizer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:23:39.24801+00:00
-- url     : https://prove2.me/theorems/bfe41207-98c1-5284-b688-fe6149982366
-- title:
--   Lemma 15 (vi), stack-machine form: computing the completion and a recovery matrix
-- statement:
--   This is the algorithmic clause of Lemma 15, for one fixed tree-stack routine.
--
--   There is a function $F$ on bit strings, computed by a stack-machine `Realizer` with polynomially bounded charge and output volume:
--   $$\mathrm{vol}(F(x))+\mathrm{time}(x)\le C(\mathrm{vol}(x)+1)^d .$$
--   It has the following property.
--
--   Let the standing assumptions of Appendix A.1 hold: $m,s,H>0$ with $sm\le H$; $M\le\mathbb F_2^N$ self-dual; $\tau$ injective linear with self-orthogonal image and $\mathrm{wt}(\tau x)=s\,\mathrm{wt}(x)$; and $M$ protected through $H$. Let $B_M$ be a row basis of $M$ and $B_C$ a row basis of $C\le\mathbb F_2^m$. The input is $B_M$, then the $N\times m$ matrix of $\tau$, then $B_C$, each encoded with `encMatrix`. On this input $F$ outputs:
--
--   1. a row basis $B$ of the completion $A=K+\tau(C)$, where $K=M\cap\tau(C)^\perp$;
--   2. followed by an $m\times N$ matrix $R$ with $Ru=0$ for all $u\in K$ and $R\tau x=x$ for all $x$.
--
--   So $R$ is the matrix of a linear recovery map as in Lemma 15 (iii). By the Turing-machine bridge `RuntimeBridge.realizer_polytime_of_volume_bound` and `recovery_spec_of_host` this gives Lemma 15. The stack-machine form also lets the main completion machine compose this routine with the host-code routine.
-- source:
--   STOC 2027 submission #5, Appendix A.1, Lemma 15 (vi) (printed p. 16); the completion algorithm of §3.1

import Mathlib
import Definitions.hex_1c.hex_7a.Def_OAIThreeMachineSched01
import Definitions.hex_97.hex_81.Def_MetricSelfDualCompletion_Completion_Supplement_Recovery

namespace MetricSelfDualCompletion.Completion.Supplement

open QAlgorithms OAI.ThreeMachine.StackCompiler

theorem completion_recovery_realizer :
    ∃ (F : List Bool → List Bool) (R : Realizer F),
      (∃ C d : ℕ, ∀ xs, volume (F xs) + R.time xs ≤ C * (volume xs + 1) ^ d) ∧
      ∀ (m N s H b k : ℕ) (M : Code N) (τ : V m →ₗ[ZMod 2] V N) (C : Code m)
        (BM : Matrix (Fin b) (Fin N) (ZMod 2)) (BC : Matrix (Fin k) (Fin m) (ZMod 2)),
        HostAssumptions s H M τ → IsRowBasis BM M → IsRowBasis BC C →
        ∃ (a : ℕ) (B : Matrix (Fin a) (Fin N) (ZMod 2)) (Rm : Matrix (Fin m) (Fin N) (ZMod 2)),
          IsRowBasis B (generalA M τ C) ∧
          F (encMatrix BM ++ encMatrix (mapMatrix τ) ++ encMatrix BC) = encMatrix B ++ encMatrix Rm ∧
          (∀ u ∈ generalK M τ C, Matrix.mulVec Rm u = 0) ∧ (∀ x, Matrix.mulVec Rm (τ x) = x) := by sorry

end MetricSelfDualCompletion.Completion.Supplement
