-- Prove2me | Theorems.hex_a0.hex_49.Thm_TightPQRepetition_Main_Theorem51_later_rounds_hybrid
-- name    : TightPQRepetition.Main.Theorem51.later_rounds_hybrid
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T13:42:31.386039+00:00
-- url     : https://prove2.me/theorems/a049e035-76d5-56e0-b561-e61430494718
-- title:
--   The hybrid argument for the rounds after the first
-- statement:
--   Under the standing assumptions of Section 5, with $E$ semantically secure: the acceptance probability of the last hybrid $H_m$ is at most the probability that the first-round hybrid $H_{1,4}$ outputs a transcript that $V$ accepts, plus $(m-1)\mu$ plus a negligible function, where $\mu=\nu/(10km)$.
-- source:
--   Brakerski, Z., Huang, A., Kalai, Y. T. and Spooner, N., Tight Post-Quantum Parallel Repetition for Private-Coin Arguments, STOC 2027 submission 158, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/158.pdf, p. 30-33, the hybrid argument for rounds 2 to m; a step of our proof of Theorem 5.1

import Definitions.hex_c8.hex_9f.Def_TightPQRepetition_Main_Reduction

namespace TightPQRepetition.Main.Theorem51

open QAlgorithms TightPQRepetition.Main

theorem later_rounds_hybrid (E : EncScheme) (hE : E.IsEfficient) (hsec : E.IsSemanticallySecure)
    (V : Verifier) (hV : V.IsEfficient)
    (B : ℕ → Strategy) (hBval : ∀ lam, (B lam).Valid) (hBsize : PolyBound fun lam => (B lam).size)
    (k k' t' : ℕ → ℕ) (hk : PolyBound k) (hk' : PolyBound k') (ht' : PolyBound t')
    (ν : ℕ → ℝ) (hν : InversePoly ν) (prog : ℝ → ℝ → RotationProgram) (c : ℝ)
    (hS : ∀ lam, (redCtx E V B k k' t' ν prog lam).Standing c)
    (r0 : (lam : ℕ) → Fin (redCtx E V B k k' t' ν prog lam).m)
    (hr0 : ∀ lam, ((r0 lam : Fin _) : ℕ) = 0) :
    ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam,
      let x := redCtx E V B k k' t' ν prog lam
      x.hmAccept ≤
        (∑ o : x.Out, x.hybrid .h14 (r0 lam) (some o) *
          (if x.V.verdict x.lam (toBits o.1)
              ((List.range x.m).map fun i =>
                let ans := List.ofFn fun ℓ : Fin x.m =>
                  x.E.dec x.lam (x.skOf (toBits (o.2.2.1 ℓ))) (coordMsg 0 (toBits (o.2.2.2.2 ℓ)))
                (x.V.query x.lam (toBits o.1) i (ans.take i), ans.getD i [])) = true
            then 1 else 0))
          + ((x.m : ℝ) - 1) * x.mu + μ lam := by sorry

end TightPQRepetition.Main.Theorem51
