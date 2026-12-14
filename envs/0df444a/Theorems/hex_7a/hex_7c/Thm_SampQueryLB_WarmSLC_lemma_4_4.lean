-- Prove2me | Theorems.hex_7a.hex_7c.Thm_SampQueryLB_WarmSLC_lemma_4_4
-- name    : SampQueryLB.WarmSLC.lemma_4_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-04T15:01:27.508622+00:00
-- url     : https://prove2.me/theorems/7a7c8b8b-527e-5ac3-a0e0-9ba754251f52
-- title:
--   Lemma 4.4 — covariance of the fields
-- statement:
--   Consider the hard family of §4.1 with coefficient law $\mu_n=N(0,I_{G_n})$, the features $\Phi_{i,p}$ of Lemma 4.3 and, for points $x,y$,
--   $$T_i(x,y)=\prod_{k=i}^{h}\Big(\frac{\langle x_k,y_k\rangle}{\|x_k\|\|y_k\|}\Big)^{K^{k-i}}. \tag{28}$$
--
--   **Lemma 4.4 (Covariance).** Under $\mu_n$, the random fields $x\mapsto C_i(x)F^\Xi_{i,p}\big(\frac{x_i}{\|x_i\|},\dots,\frac{x_h}{\|x_h\|}\big)=\langle\Xi_{i,p},\Phi_{i,p}(x)\rangle$ are centered Gaussian and independent for distinct source–degree pairs $(i,p)$.
--
--   1. *Gaussian structure and covariance.* Their covariance kernels are
--   $$\langle\Phi_{i,p}(x),\Phi_{i,p}(y)\rangle=n\,a_{i,p}^2\,C_i(x)\,C_i(y)\,T_i(x,y)^p. \tag{29}$$
--   The kernel is zero whenever a participating block vanishes.
--   2. *Derivative covariance.* For any directions $v,w$,
--   $$\langle D_v\Phi_{i,p}(x),D_w\Phi_{i,p}(y)\rangle=n\,a_{i,p}^2\,\frac{\partial^2}{\partial s\,\partial t}\Big[C_i(x+sv)\,C_i(y+tw)\,T_i(x+sv,y+tw)^p\Big]\Big|_{s=t=0}.$$
--   3. *Ancestor correlation.* For $0\le j<i\le h$, $|T_j(x,y)|\le|T_i(x,y)|^{K^{i-j}}$ (30) whenever all blocks $j,\dots,h$ of both points are nonzero.
--
--   **Formalization Note.** The statement is for every block dimension $n$. It is a conjunction of:
--   - for every $(i,p)$, the process $(x,\Xi)\mapsto\langle\Xi_{i,p},\Phi_{i,p}(x)\rangle$ is a Gaussian process under $\mu_n$ (Mathlib's `IsGaussianProcess`: every finite-dimensional distribution is Gaussian) with mean $0$ at every point;
--   - the processes of the distinct pairs $(i,p)$, as random elements of the space of functions on $\mathbb R^{(h+1)n}$ with the product σ-algebra, are mutually independent (`iIndepFun`);
--   - item 1 as two equalities for all $x,y$: $\mathbb E[H_{i,p}(x)H_{i,p}(y)]=\langle\Phi_{i,p}(x),\Phi_{i,p}(y)\rangle$ and identity (29). In Lean a quotient by $0$ is $0$ and $C_i$ vanishes when a participating block vanishes, so (29) holds for all points and both sides are $0$ in that case;
--   - item 2 with the mixed derivative written as the derivative in $s$ at $0$ of the derivative in $t$ at $0$;
--   - item 3 as printed.
--
--   Differences from the source:
--   - reading: "the random fields are centered Gaussian and independent for distinct pairs" → Gaussian process with zero mean, and mutual independence of the processes as function-valued random variables; reason: this is the standard meaning for random fields; the proof in the source (finitely many values are linear in $\Xi_{i,p}$, and the vectors $\Xi_{i,p}$ are independent) proves exactly this
-- source:
--   Zhou, Suzuki, Towards the Query Complexity of Sampling under Strong Log-Concavity and Log-Sobolev Inequalities, arXiv:2611.05813 (held version dated November 3, 2026, sha256 966f8fc0…184c), p. 31, Lemma 4.4 (PDF p. 34)

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_76.hex_ce.Def_SampQueryLB_WarmSLC_HardFamily
open MeasureTheory OAI.LogConcaveSampling ProbabilityTheory Filter
open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace SampQueryLB.WarmSLC

/-- Lemma 4.4 (Covariance). Under `µ_n` the random fields
`x ↦ C_i(x) F^Ξ_{i,p}(x_i/‖x_i‖, …, x_h/‖x_h‖) = ⟨Ξ_{i,p}, Φ_{i,p}(x)⟩` are centered Gaussian
processes, independent for distinct source–degree pairs `(i, p)`.

1. Their covariance kernels are `⟨Φ_{i,p}(x), Φ_{i,p}(y)⟩ = n a_{i,p}² C_i(x) C_i(y) T_i(x, y)^p`
   (29), for all `x`, `y` (both sides vanish when a participating block vanishes).
2. For any directions `v`, `w`,
   `⟨D_v Φ_{i,p}(x), D_w Φ_{i,p}(y)⟩ = n a_{i,p}² ∂²/∂s∂t [C_i(x+sv) C_i(y+tw) T_i(x+sv, y+tw)^p]`
   at `s = t = 0`.
3. For `j < i`, `|T_j(x, y)| ≤ |T_i(x, y)|^{K^{i-j}}` (30) whenever all blocks `j, …, h` of both
   points are nonzero. -/
theorem lemma_4_4 (n : ℕ) :
    -- centered Gaussian processes, independent for distinct pairs `(i, p)`
    (∀ (i : Lvl n) (p : Deg n),
        IsGaussianProcess (fun (x : Point (dn n)) (Ξ : Coef n) => fieldp Ξ i p x) (mu n) ∧
        ∀ x : Point (dn n), ∫ Ξ, fieldp Ξ i p x ∂(mu n) = 0) ∧
    iIndepFun (fun (ip : Lvl n × Deg n) (Ξ : Coef n) (x : Point (dn n)) => fieldp Ξ ip.1 ip.2 x)
      (mu n) ∧
    -- 1. covariance kernel (29)
    (∀ (i : Lvl n) (p : Deg n) (x y : Point (dn n)),
        ∫ Ξ, fieldp Ξ i p x * fieldp Ξ i p y ∂(mu n) = ⟪feat i p x, feat i p y⟫ ∧
        ⟪feat i p x, feat i p y⟫ =
          (n : ℝ) * aa n i p ^ 2 * Ccut i x * Ccut i y * Tcorr i x y ^ p.1) ∧
    -- 2. derivative covariance
    (∀ (i : Lvl n) (p : Deg n) (x y v w : Point (dn n)),
        ⟪fderiv ℝ (feat i p) x v, fderiv ℝ (feat i p) y w⟫ =
          (n : ℝ) * aa n i p ^ 2 *
            deriv (fun s : ℝ => deriv (fun t : ℝ =>
              Ccut i (x + s • v) * Ccut i (y + t • w) *
                Tcorr i (x + s • v) (y + t • w) ^ p.1) 0) 0) ∧
    -- 3. ancestor correlation (30)
    (∀ (i j : Lvl n) (x y : Point (dn n)), j < i →
        (∀ k : Lvl n, j ≤ k → blk x k ≠ 0 ∧ blk y k ≠ 0) →
        |Tcorr j x y| ≤ |Tcorr i x y| ^ (KK n ^ ((i : ℕ) - j))) := by sorry

end SampQueryLB.WarmSLC
