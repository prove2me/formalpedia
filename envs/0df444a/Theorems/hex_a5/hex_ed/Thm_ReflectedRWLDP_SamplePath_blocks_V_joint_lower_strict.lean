-- Prove2me | Theorems.hex_a5.hex_ed.Thm_ReflectedRWLDP_SamplePath_blocks_V_joint_lower_strict
-- name    : ReflectedRWLDP.SamplePath.blocks_V_joint_lower_strict
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T08:19:44.191753+00:00
-- url     : https://prove2.me/theorems/a5eda5ed-aed4-5614-a639-9b6a781e1167
-- title:
--   Joint lower bound for the blocks of $\bar Z_n$ and $V_n/n$ (strict times)
-- statement:
--   This is the finite-dimensional form of the joint large deviations of $(\bar Z_n,\bar S_n)$ used in the proof of Theorem 2.1 of Bazhba, Blanchet, Rhee and Zwart (p. 17). It combines Lemma 3.3 (the blocks of $\bar Z_n$) with Lemma 3.1/Theorem 2.3 (the last busy-period area $V_n$).
--
--   Let $X$ be the reflected random walk under the standing assumptions, $\alpha=1/(1+p)$, with $W_j$ the busy-period areas, $N(m)$ the number of returns to $0$ up to time $m$, and $V_n=\sum_{i=T_{N(n)}+1}^n X_i^p$ the area of the busy period straddling $n$. Fix strictly increasing times $0=t_0<t_1<\dots<t_k\le1$. Let
--   $$x^{(n)}_i=\frac1n\sum_{j=N(nt_{i-1})+1}^{N(nt_i)}W_j\quad(i=1,\dots,k),$$
--   and let
--   $$I_{\mathbf t}(x)=\mathcal B_0^*\sum_{i=1}^k (x_i-\lambda\Delta t_i)^\alpha$$
--   when $x_i\ge\lambda\Delta t_i$ for all $i$, and $I_{\mathbf t}(x)=\infty$ otherwise. Then for every open $O\subseteq\mathbb R^k_+$ and every interval $(a,b)$ with $b>0$,
--   $$\liminf_{n\to\infty}\frac1{n^\alpha}\log\mathbf P\Bigl(x^{(n)}\in O,\ \tfrac1nV_n\in(a,b)\Bigr)\ \ge\ -\inf_{x\in O}I_{\mathbf t}(x)-\mathcal B_0^*\,(a\vee 0)^\alpha .$$
--
--   The paper derives the joint LDP of $(\bar Z_n,\bar S_n)$ from a claimed independence of $\bar Z_n$ and $\bar S_n$. They are not independent, since both depend on $T_{N(n)}$. They are, however, asymptotically independent at this scale, because a large block value and a large $V_n$ come from different busy periods. This statement records exactly the part of the joint behaviour that the lower bound of Theorem 2.1 needs.
--
--   **Formalization Note** The block vector is `blockVec`, with the sup distance on $\mathbb R^k_+$. Probabilities are evaluated with the outer measure.
-- source:
--   Bazhba–Blanchet–Rhee–Zwart, arXiv:2003.14381v3, proof of Theorem 2.1 (p. 17), combining Lemma 3.1 (p. 9) and Lemma 3.3 (p. 12); rates (3.1), (3.7)

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_8f.hex_cc.Def_MFGLimit_LDP_LDP
import Definitions.hex_21.hex_1a.Def_ReflectedRWLDP_SamplePath_PathSpace
import Definitions.hex_d1.hex_c6.Def_ReflectedRWLDP_SamplePath_LDP
import Definitions.hex_90.hex_0c.Def_ReflectedRWLDP_SamplePath_Model
import Definitions.hex_fd.hex_1c.Def_ReflectedRWLDP_SamplePath_RateFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

/-- Joint lower bound for the grid blocks of `Z̄_n` and `V_n / n` (the finite-dimensional form of the
joint LDP of `(Z̄_n, S̄_n)` with rate `I_Z(ξ) + I_S(ζ)` used in the proof of Theorem 2.1, p. 17):
for `0 = t₀ < t₁ < ⋯ < t_k ≤ 1`, an open `O ⊆ ℝ^k_+` and an interval `(a, b)` with `b > 0`,
`liminf_n n^{−α} log P(block vector ∈ O, V_n/n ∈ (a,b)) ≥ −inf_O I_𝐭 − B*₀ (a ∨ 0)^α`. -/
theorem blocks_V_joint_lower_strict {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : ℕ → Ω → ℝ) (p : ℝ) (h : Standing P U p) (k : ℕ) (hk : 0 < k) (t : Fin (k + 1) → ℝ)
    (ht0 : t 0 = 0) (ht : StrictMono t) (hlast : t (Fin.last k) ≤ 1) (O : Set (NonnegVec k))
    (hO : MFGLimit.LDP.IsOpenD edist O) (a b : ℝ) (hb : 0 < b) (hab : a < b) :
    -(((⨅ x ∈ O, rateBlock P U p t x) +
        Bstar P U p 0 * ENNReal.ofReal ((max a 0) ^ alpha p) : ℝ≥0∞) : EReal) ≤
      liminf (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
        (P {ω | blockVec U p t n ω ∈ O ∧ (n : ℝ)⁻¹ * V (chain U ω) p n ∈ Ioo a b})) atTop := by
  sorry

end ReflectedRWLDP.SamplePath
