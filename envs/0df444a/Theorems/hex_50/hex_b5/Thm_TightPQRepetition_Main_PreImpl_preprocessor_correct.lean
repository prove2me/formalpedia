-- Prove2me | Theorems.hex_50.hex_b5.Thm_TightPQRepetition_Main_PreImpl_preprocessor_correct
-- name    : TightPQRepetition.Main.PreImpl.preprocessor_correct
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T12:36:38.159338+00:00
-- url     : https://prove2.me/theorems/50b5b279-89a4-53ae-b9b6-1d0e0f529c85
-- title:
--   The concrete preprocessor finds a minimal sub-verifier with overwhelming probability
-- statement:
--   Let $B$ be a valid strategy, $1\le k$, $t\le k$, $0<\nu\le 1$, $0\le\varepsilon\le 1$, and let $a_\nu$, $a_\varepsilon$ be dyadic approximations of $\nu$ and $\varepsilon$ at the precision used by `TightPQRepetition.Main.PreImpl.TP E V`. Then the output of this transformation run with oracle access to $B$ is well formed with probability exactly $1$; and if $B$ succeeds against $\hat V^{k,t}$ with probability at least $\mathsf B(k,t,\varepsilon)+\nu$, then with probability at least $1-2^{-\lambda}$ the output is good: it satisfies the success lower bound for the simulating adversary and, unless $|S|=1$, the conditional tail bounds of part 2 of Lemma 3.7.
-- source:
--   Brakerski, Z., Huang, A., Kalai, Y. T. and Spooner, N., Tight Post-Quantum Parallel Repetition for Private-Coin Arguments, STOC 2027 submission 158, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/158.pdf, p. 37-38, the correctness of T (Lemma 3.7, part 2); a step of our proof of Lemma 3.7

import Definitions.hex_69.hex_5c.Def_TightPQRepetition_PreImpl

namespace TightPQRepetition.Main.PreImpl

open TightPQRepetition.Main

theorem preprocessor_correct (E : EncScheme) (V : Verifier) (p : PreParams) (B : Strategy)
    (hB : B.Valid) (hk : 1 ≤ p.k) (htk : p.t ≤ p.k) (hν0 : 0 < p.ν) (hν1 : p.ν ≤ 1)
    (hε0 : 0 ≤ p.ε) (hε1 : p.ε ≤ 1) (aν aε : Bits)
    (haν : IsApprox p.ν ((TP E V).prec p.index) aν)
    (haε : IsApprox p.ε ((TP E V).prec p.index) aε) :
    (TP E V).outputProb E V p aν aε B (fun o => o.IsWellFormed V p) = 1 ∧
      (binomTail p.k p.t p.ε + p.ν ≤ B.acceptProb (hatPar E V p.k p.t) p.lam →
        1 - (1 / 2 : ℝ) ^ p.lam ≤
          (TP E V).outputProb E V p aν aε B (fun o => o.IsGood E V B p)) := by sorry

end TightPQRepetition.Main.PreImpl
