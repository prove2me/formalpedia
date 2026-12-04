-- Prove2me | Theorems.hex_d2.hex_36.Thm_EuclidDiamStream_path_independent_reduction_scaled
-- name    : EuclidDiamStream.path_independent_reduction_scaled
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-03T11:00:40.31733+00:00
-- url     : https://prove2.me/theorems/d2364aef-d20e-57d4-91e6-c731d2f07a8d
-- title:
--   Path-independent reduction for the diameter problem, all scalings (cited streaming-to-sketching step)
-- statement:
--   Fix $n\ge2$, $c>1$, $\Delta\ge1$, positive integers $P,U$, and let $d=d(n,c)$, $r=\sqrt d/(c\sqrt3)$ and $\mathcal D$ be the hard distribution of Definition 3.1. There is an absolute constant $K>0$ such that the following holds for every $\delta>0$. Let $A$ be a randomized streaming algorithm over $\{0,\dots,\Delta\}^d$ with finite seed set that solves $(r,c,n)$-diameter with error $\delta$ on all strict-turnstile streams. Then for every $m\ge1$ there is a randomized streaming algorithm $B$ with a finite seed set such that:
--
--   1. **path independence:** for each seed, the final state of $B$ on a legal stream depends only on the stream's frequency vector;
--   2. **space:** $S^+(B,m)\le S^+(A,m)$;
--   3. **average correctness at every scale:** for every integer $k\ge1$ and any choice, for each nonnegative $v$, of a legal stream $\sigma_v$ with frequency vector $kv$,
--   $$\sum_v \mathcal D(v)\,\Pr_{\rho}\big[\mathrm{diam}_{r,c,n}(v)\ne *\ \text{and}\ B_\rho(\sigma_v)\ne \mathrm{diam}_{r,c,n}(v)\big]\le K\delta .$$
--
--   **Formalization Note.** The paper cites this step rather than proving it (Appendix B, from [KPSW25]). The cited source is wider in its hypotheses than this statement: Theorem 8 of Khanna, Padaki, Singal, Waingarten (arXiv:2510.04918) is for the general turnstile model, where the algorithm is correct on every stream, intermediate frequencies may be negative, and the state set is finite at every frequency bound. Here, following the mission's definitions, $A$ is correct only on strict-turnstile streams, and $S^+(A,\cdot)$ may be infinite at bounds other than $m$. The cited proof does not directly give this strict-turnstile form, so whether it holds is not settled by the literature as far as we checked. Correctness of $B$ is required only on average over $\mathcal D$, at the scalings $kv$ ($\mathrm{diam}_{r,c,n}(kv)=\mathrm{diam}_{r,c,n}(v)$), which is what the reduction of Lemma 3.9 uses. The statement is Open.
-- source:
--   The first step ("Path-independence") of Appendix B of Padaki, Singal, Waingarten, "A Near-Optimal Space Lower Bound for Euclidean Diameter Estimation in Dynamic Streams", p.19-20, which cites Theorem 4 of Khanna, Padaki, Singal, Waingarten (FOCS 2025); the technique goes back to Ganguly (CSR 2008) and Li, Nguyen, Woodruff (STOC 2014).

import Mathlib
import Definitions.hex_ed.hex_44.Def_EuclidDiamStream_hardDist
import Definitions.hex_69.hex_10.Def_EuclidDiamStream_Solves
import Definitions.hex_8f.hex_5c.Def_EuclidDiamStream_spaceComplexity

namespace EuclidDiamStream

theorem path_independent_reduction_scaled :
    ∃ K : ℝ, 0 < K ∧ ∀ δ : ℝ, 0 < δ → ∀ c : ℝ, 1 < c → ∀ n : ℕ, 2 ≤ n →
      ∀ Δ : ℕ, 1 ≤ Δ → ∀ P U : ℕ+,
      ∀ (R W : Type) [Fintype R] (A : StreamAlg (Point (hardDim n c) Δ) R W),
        A.Solves (hardScale n c) c n δ →
        ∀ m : ℕ, 1 ≤ m →
          ∃ (R' W' : Type) (_ : Fintype R') (B : StreamAlg (Point (hardDim n c) Δ) R' W'),
            (∀ (ρ : R') (σ τ : List (Point (hardDim n c) Δ × Bool)),
              BoolCSPDel.IsLegal σ → BoolCSPDel.IsLegal τ → BoolCSPDel.freq σ = BoolCSPDel.freq τ →
                B.toTurnstileAlg.run ρ σ = B.toTurnstileAlg.run ρ τ) ∧
            B.spaceComplexity m ≤ A.spaceComplexity m ∧
            ∀ k : ℕ, 1 ≤ k →
            ∀ σ : (Point (hardDim n c) Δ → ℤ) → List (Point (hardDim n c) Δ × Bool),
              (∀ v, (∀ x, 0 ≤ v x) → BoolCSPDel.IsLegal (σ v) ∧ BoolCSPDel.freq (σ v) = (k : ℤ) • v) →
              (∑' v, hardDist n c Δ P U v * B.μ.toOuterMeasure
                  {ρ | diamGap (hardScale n c) c n v ≠ none ∧
                    some (B.out ρ (B.toTurnstileAlg.run ρ (σ v))) ≠ diamGap (hardScale n c) c n v})
                ≤ ENNReal.ofReal (K * δ) := by sorry

end EuclidDiamStream
