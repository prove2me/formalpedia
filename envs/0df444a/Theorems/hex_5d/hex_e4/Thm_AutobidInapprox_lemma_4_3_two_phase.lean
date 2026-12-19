-- Prove2me | Theorems.hex_5d.hex_e4.Thm_AutobidInapprox_lemma_4_3_two_phase
-- name    : AutobidInapprox.lemma_4_3_two_phase
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:13:14.493082+00:00
-- url     : https://prove2.me/theorems/5de466ce-80c2-55d6-b47e-bb3748989fbf
-- title:
--   Two-phase sequences: Lemma 4.3's bound $T(\lambda-2)/\lambda$ is asymptotically tight
-- statement:
--   This theorem gives a family of sequences showing that the bound $|\mathcal T_{\mathrm{sound}}|\ge T(\lambda-2)/\lambda$ of Lemma 4.3 is asymptotically tight for every $\lambda>2$, not only at the threshold $\lambda=2$.
--
--   The label assignment gadget (equation (5), Table 1) has $n=|\Sigma|$ label autobidders and $n+1$ items: item $\sigma'$ for each label, and one shared item. Autobidder $\sigma$ values item $\sigma'$ at $\eta M$ if $\sigma=\sigma'$ and at $\eta$ otherwise, and values the shared item at $\eta K$.
--
--   **Statement.** Let $n\ge2$, $\eta>0$, $K\ge0$, $1\le h\le M$, $T\ge1$ and $0\le F\le T$. Consider the two-phase sequence:
--
--   - in rounds $1,\dots,F$ every label uses multiplier $h$;
--   - in rounds $F+1,\dots,T$ every label uses multiplier $1$;
--   - in every round each label wins its own item and receives a $1/n$ share of the shared item.
--
--   Suppose
--   $$
--   F\,\eta\Big((h-1)\Big(1+\frac Kn\Big)-(M-1)\Big) \le (T-F)\,\eta\,(M-1) + \beta T .
--   $$
--   Then the sequence satisfies the $\beta$-approximate time-average RoS constraints (Definition 4.1). Moreover, for every threshold $\theta$ with $1\le\theta<h$, exactly $T-F$ rounds have second highest multiplier at most $\theta$.
--
--   **Tightness of Lemma 4.3.** Take $\beta=\eta M$, the largest slack Lemma 4.3 allows, and $\theta=\lambda Mn/K+1$ with $h$ slightly above $\theta$. The condition then reads
--   $$
--   F\,(h-1)\Big(1+\frac Kn\Big)\le T(2M-1),
--   $$
--   so one can take
--   $$
--   \frac FT \approx \frac{2M-1}{\lambda M(1+n/K)} \to \frac2\lambda \qquad (M,K\to\infty).
--   $$
--   The number of sound rounds $T-F$ is then about $T(\lambda-2)/\lambda$, matching the guarantee of Lemma 4.3.
--
--   **Formalization Note** The gadget is `labelGadget L η M K`, and the second highest multiplier is `secondHighest`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Lemma 4.3 (pp. 19-20; proof p. 32), Definition 4.1 (pp. 18-19), label assignment gadget equation (5) and Table 1 (p. 12)

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Two-phase sequences: Lemma 4.3 is asymptotically tight** (arXiv:2602.09110v1, Lemma 4.3,
pp. 19-20, proof p. 32). In the label assignment gadget with `n = |Σ| ≥ 2` labels, `η > 0`, `K ≥ 0`
and `1 ≤ h ≤ M`, consider the sequence in which every label uses multiplier `h` in rounds
`1, …, F` and multiplier `1` in rounds `F + 1, …, T`, wins its own item and receives a `1/n` share
of the shared item in every round. If
`F·η((h − 1)(1 + K/n) − (M − 1)) ≤ (T − F)·η(M − 1) + βT`, the sequence satisfies Definition 4.1
with slack `β`, and for every threshold `θ` with `1 ≤ θ < h` exactly `T − F` rounds have second
highest multiplier at most `θ`. -/
theorem lemma_4_3_two_phase (L : Type) [Fintype L] (hL : 2 ≤ Fintype.card L)
    (η M K h β : ℝ) (hη : 0 < η) (hK : 0 ≤ K) (h1 : 1 ≤ h) (hM : h ≤ M)
    (T F : ℕ) (hT : 1 ≤ T) (hF : F ≤ T)
    (hros : (F : ℝ) * (η * ((h - 1) * (1 + K / Fintype.card L) - (M - 1))) ≤
      ((T : ℝ) - F) * (η * (M - 1)) + β * T) :
    ∃ (m : ℕ → L → ℝ) (x : ℕ → L → Option L → ℝ),
      (labelGadget L η M K).IsSecondPriceSeq T β m x ∧
      (∀ t σ, m t σ = if t ≤ F then h else 1) ∧
      ∀ θ : ℝ, 1 ≤ θ → θ < h →
        ((Finset.Icc 1 T).filter (fun t => secondHighest (m t) ≤ θ)).card = T - F := by
  sorry

end AutobidInapprox
