-- Prove2me | Theorems.hex_7e.hex_ff.Thm_TightPQRepetition_Main_Theorem51_algorithm1_prover
-- name    : TightPQRepetition.Main.Theorem51.algorithm1_prover
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T13:42:36.664174+00:00
-- url     : https://prove2.me/theorems/7eff171a-8ff6-5ba4-a043-5ff2fb33a138
-- title:
--   Algorithm 1 is a QPT prover doing at least as well as the first hybrid
-- statement:
--   Let $E$, $V$ be efficient and $B$ a family of valid, polynomial-size provers satisfying the standing assumptions of Section 5 at every $\lambda$. Then there is a QPT prover $A$ against $V$ whose acceptance probability is at least the probability that the hybrid $H_0$ (at the first round) outputs a transcript that $V$ accepts.
-- source:
--   Brakerski, Z., Huang, A., Kalai, Y. T. and Spooner, N., Tight Post-Quantum Parallel Repetition for Private-Coin Arguments, STOC 2027 submission 158, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/158.pdf, p. 26, Algorithm 1 as a quantum polynomial-time prover; a step of our proof of Theorem 5.1

import Definitions.hex_c8.hex_9f.Def_TightPQRepetition_Main_Reduction

namespace TightPQRepetition.Main.Theorem51

open QAlgorithms TightPQRepetition.Main

theorem algorithm1_prover (E : EncScheme) (hE : E.IsEfficient) (V : Verifier) (hV : V.IsEfficient)
    (B : ℕ → Strategy) (hBval : ∀ lam, (B lam).Valid) (hBsize : PolyBound fun lam => (B lam).size)
    (k k' t' : ℕ → ℕ) (hk : PolyBound k) (hk' : PolyBound k') (ht' : PolyBound t')
    (ν : ℕ → ℝ) (hν : InversePoly ν) (prog : ℝ → ℝ → RotationProgram) (c : ℝ)
    (hS : ∀ lam, (redCtx E V B k k' t' ν prog lam).Standing c) :
    ∃ A : ℕ → Strategy, IsQPT A ∧
      ∀ (lam : ℕ) (r0 : Fin (redCtx E V B k k' t' ν prog lam).m), (r0 : ℕ) = 0 →
        let x := redCtx E V B k k' t' ν prog lam
        ∑ o : x.Out, x.hybrid .h0 r0 (some o) *
          (if x.V.verdict x.lam (toBits o.1)
              ((List.range x.m).map fun i =>
                let ans := List.ofFn fun ℓ : Fin x.m =>
                  x.E.dec x.lam (x.skOf (toBits (o.2.2.1 ℓ))) (coordMsg 0 (toBits (o.2.2.2.2 ℓ)))
                (x.V.query x.lam (toBits o.1) i (ans.take i), ans.getD i [])) = true
            then 1 else 0)
          ≤ (A lam).acceptProb V lam := by sorry

end TightPQRepetition.Main.Theorem51
