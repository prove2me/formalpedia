-- Prove2me | Theorems.hex_5e.hex_62.Thm_SharpQCap_lemma_5
-- name    : SharpQCap.lemma_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:12:34.360643+00:00
-- url     : https://prove2.me/theorems/5e628c79-9684-5a3c-9998-df1f49143908
-- title:
--   Lemma 5 — $\limsup_n\frac1n\log N_E(n,1-\lambda_n\mid\mathcal M)\le g_{\mathcal M}(c)$ for antidegradable $\mathcal M$
-- statement:
--   There are universal constants $K,c_0>0$ such that for every antidegradable channel $\mathcal M:A'\to B$ with output dimension $d_{\mathcal M}=|B|$, putting $g(c)=\frac12h_2(K\sqrt c)+K\sqrt c\log d_{\mathcal M}+2c$:
--
--   1. for every $0<c\le c_0$ and every sequence $\lambda_n\ge2^{-cn}/10$, $\limsup_{n\to\infty}\frac1n\log N_E(n,1-\lambda_n\mid\mathcal M)\le g(c)$, i.e. for every $\delta>0$, eventually $\frac1n\log N_E(n,1-\lambda_n\mid\mathcal M)\le g(c)+\delta$;
--   2. $g(c)\to0$ as $c\downarrow0$.
--
--   Differences from the source:
--   - encoding: lim sup_n (1/n) log N_E(n, 1 − λ_n | M) ≤ g_M(c) → ∀ δ > 0, eventually (1/n) log₂ N_E(n, 1 − λ_n | M) ≤ g(c) + δ; reason: equivalent to the lim sup bound in the extended reals; avoids the junk value of a real lim sup of an unbounded sequence
--   - encoding: N_E(n, ε | M), the largest M → sSup in ℕ of {M ≥ 1 | some scheme has √(1 − F) ≤ ε}; reason: for ε = 1 − λ_n < 1 the set is bounded (Lemma S5), so the sSup is the maximum; when λ_n > 1 no scheme qualifies, N_E = 0 and log₂ 0 = 0 ≤ g(c) + δ, a case the paper does not consider
-- source:
--   Kondra, Brinster, Kampermann, Bruß, Wyderka, Sharp Quantum Capacity Thresholds, arXiv:2608.01308v1, Lemma 5, p. 6

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy
import Definitions.hex_90.hex_ff.Def_SharpQCap_Channels
import Definitions.hex_74.hex_86.Def_SharpQCap_Codes

/-!
Kondra, Brinster, Kampermann, Bruß, Wyderka, arXiv:2608.01308v1, Lemma 5, p. 6:
"There are universal constants `K > 0` and `c₀ > 0` with the following property. Let `M` be
antidegradable with output dimension `d_M`, let `0 < c ≤ c₀`, and let `λ_n ≥ 2^{−cn}/10`. Then
`lim sup_{n→∞} (1/n) log N_E(n, 1 − λ_n | M) ≤ g_M(c)` (38), where
`g_M(c) := ½ h₂(K√c) + K√c log d_M + 2c` and `g_M(c) → 0` as `c ↓ 0`."

The `lim sup … ≤ g` is written in its eventual form (`∀ δ > 0`, eventually `≤ g + δ`), which is
equivalent to the `lim sup` bound in `EReal`. `h₂` is the published binary entropy in bits.
-/

open Filter Topology

namespace SharpQCap

open WildeQIT

/-- **Lemma 5.** Rate bound for antidegradable channels at exponentially small fidelity. `K` and
`c₀` are universal: chosen before the channel, `c` and the sequence `λ`. -/
theorem lemma_5 : ∃ K : ℝ, 0 < K ∧ ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]
      (Mch : QChannel A' B), IsAntidegradable Mch →
      let g : ℝ → ℝ := fun c => binaryEntropy (K * Real.sqrt c) / 2 +
        K * Real.sqrt c * Real.logb 2 (Fintype.card B) + 2 * c
      (∀ c : ℝ, 0 < c → c ≤ c₀ → ∀ lam : ℕ → ℝ, (∀ n : ℕ, (2 : ℝ) ^ (-(c * n)) / 10 ≤ lam n) →
        ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
          Real.logb 2 (NE Mch n (1 - lam n)) / n ≤ g c + δ) ∧
      Tendsto g (𝓝[>] 0) (𝓝 0) := by sorry

end SharpQCap
