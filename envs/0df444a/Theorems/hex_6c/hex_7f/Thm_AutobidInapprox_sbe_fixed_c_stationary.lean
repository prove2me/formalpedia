-- Prove2me | Theorems.hex_6c.hex_7f.Thm_AutobidInapprox_sbe_fixed_c_stationary
-- name    : AutobidInapprox.sbe_fixed_c_stationary
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:11:31.160872+00:00
-- url     : https://prove2.me/theorems/6c7f213f-45b6-5bdf-870c-65d908b2b0d5
-- title:
--   With a fixed responsiveness constant, stationary responsive sequences on the PoA instance have welfare $1+\varepsilon$
-- statement:
--   Fix $0<\varepsilon<1$ and consider the instance with two autobidders and two items, values $v_{0\cdot}=(1,\varepsilon)$ and $v_{1\cdot}=(0,1)$, cap $M=2/\varepsilon$, and no reserve prices. Every autobidding equilibrium of this instance has welfare $1+\varepsilon$, while $\mathrm{OPT}=2$.
--
--   Fix a responsiveness constant $c>0$ **in advance**, and parameters $0<\mu<1$ and $\alpha$ with
--
--   $$
--   \mu<\frac{c\varepsilon}{1+c\varepsilon},\qquad \alpha T<T-1,\qquad T\ge2 .
--   $$
--
--   Let $(\bar m,\bar x)$ be used in every round $t=1,\dots,T$ (a stationary sequence), and suppose:
--
--   1. the sequence satisfies the exact ($\beta=0$) time-average RoS constraints of Definition 4.1;
--   2. $\bar m_i\ge m_{\mathrm{safe},i}$ for both autobidders (Item 2 of Definition 4.7);
--   3. Item 3 of Definition 4.7 holds **with this constant $c$**: for every $s>0$, autobidder $i$ and rounds $t_1<t_2$ with $t_2-t_1>\alpha T$ and $r^{(\tau)}_i\ge1+s$ for $\tau\in[t_1,t_2-1]$, the average multiplier of $i$ over $(t_1,t_2]$ is at least $\min\{M,(1+cs)\,m_{\mathrm{safe},i}\}$.
--
--   Then $\mathrm{Wel}(\bar x)=1+\varepsilon$.
--
--   This contrasts with the case where $c$ may be chosen per sequence. There, constant responsive sequences on the same instance reach welfare $2-\theta(1-\varepsilon)$ for every $\theta\in(0,1]$, so the responsive benchmark equals $\mathrm{OPT}$. Reading Definition 4.7 with $c$ fixed before the sequence (as Lemma 4.8 and Claim A.1 provide for the update rules) restores the equilibrium-like behaviour that the soundness of Theorem 4.9 relies on.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definitions 4.6-4.7 (pp. 20-21), Lemma 4.8 and Claim A.1 (pp. 21, 37), proof of Theorem 4.9 (p. 35)

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **With a fixed responsiveness constant, stationary responsive sequences on the price-of-anarchy
instance are no better than equilibria** (Definition 4.7 read with the constant `c` fixed in advance,
arXiv:2602.09110v1, p. 21; cf. Lemma 4.8, where `c` comes from the update rule). For `0 < ε < 1`
consider two autobidders and two items with values `(1, ε)` and `(0, 1)`, cap `M = 2/ε` and no
reserve prices. Fix `c > 0` and `0 < μ < 1` with `μ < cε/(1 + cε)`, and a horizon `T ≥ 2` with
`α T < T − 1`. Let the constant sequence `(m̄, x̄)` satisfy the exact (`β = 0`) time-average RoS
constraints (Definition 4.1), Item 2 of Definition 4.7, and Item 3 of Definition 4.7 with this
constant `c`. Then its welfare is `1 + ε`, the welfare of every autobidding equilibrium. -/
theorem sbe_fixed_c_stationary (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (c μ α : ℝ) (hc : 0 < c)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hμc : μ < c * ε / (1 + c * ε)) (T : ℕ) (hT : 2 ≤ T)
    (hαT : α * T < (T : ℝ) - 1) (mb : Fin 2 → ℝ) (xb : Fin 2 → Fin 2 → ℝ) :
    let I : Instance (Fin 2) (Fin 2) :=
      { val := ![![1, ε], ![0, 1]], M := 2 / ε, reserve := fun _ => 0, signal := fun _ _ => 0 }
    I.IsSecondPriceSeq T 0 (fun _ => mb) (fun _ => xb) →
    (∀ i, I.msafe μ i ≤ mb i) →
    (∀ s : ℝ, 0 < s → ∀ i, ∀ t₁ ∈ Finset.Icc 1 T, ∀ t₂ ∈ Finset.Icc 1 T,
      α * (T : ℝ) < (t₂ : ℝ) - t₁ →
      (∀ τ ∈ Finset.Icc t₁ (t₂ - 1),
        ENNReal.ofReal (1 + s) ≤ I.ratio (fun _ => mb) (fun _ => xb) i τ) →
      min I.M ((1 + c * s) * I.msafe μ i) ≤
        (1 / ((t₂ : ℝ) - t₁)) * ∑ τ ∈ Finset.Icc (t₁ + 1) t₂, (fun _ : ℕ => mb) τ i) →
    I.welfare xb = 1 + ε := by
  sorry

end AutobidInapprox
