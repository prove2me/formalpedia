-- Prove2me | Theorems.hex_b7.hex_2f.Thm_AutobidInapprox_corollary_4_4_union_tight
-- name    : AutobidInapprox.corollary_4_4_union_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:25:44.574244+00:00
-- url     : https://prove2.me/theorems/b72feee7-8199-526a-ace1-a30010558729
-- title:
--   Corollary 4.4 is tight: disjoint high windows leave exactly $T-dF$ sound rounds
-- statement:
--   This result shows that the union bound in Corollary 4.4 is tight.
--
--   Corollary 4.4 states the following. For $d$ label assignment gadgets $G^d$ side by side, let $\mathcal T_{\mathrm{sound}}$ be the set of rounds in which every gadget's second highest multiplier is at most $\lambda M|\Sigma|/K+1$. Then every second-price sequence satisfying the $\beta$-approximate time-average RoS constraints with $\beta \le \eta M$ has
--
--   $$
--   |\mathcal T_{\mathrm{sound}}| \ge T\Bigl(1-\frac{2d}{\lambda}\Bigr).
--   $$
--
--   **Statement.** Let $|\Sigma| \ge 2$, $\eta > 0$, $K \ge 0$, $1 \le h \le M$, and let $T \ge 1$ and $F$ be integers with $dF \le T$. Suppose
--
--   $$
--   F\,\eta\Bigl((h-1)\Bigl(1+\frac{K}{|\Sigma|}\Bigr)-(M-1)\Bigr) \;\le\; (T-F)\,\eta\,(M-1) + \beta T .
--   $$
--
--   Give gadget $i \in \{0,\dots,d-1\}$ its own window of $F$ rounds, $iF < t \le (i+1)F$. In every round of its window, all labels of gadget $i$ use multiplier $h$; in every other round they use $1$. With the canonical allocation in every round (each label wins its own item, the shared item is split evenly), this is a second-price sequence of $G^d$ satisfying the $\beta$-approximate time-average RoS constraints. Moreover, for every threshold $\theta$ with $1 \le \theta < h$,
--
--   $$
--   \bigl|\{t \in [T] : \text{every gadget's second highest multiplier is at most } \theta\}\bigr| = T - dF .
--   $$
--
--   **Why this is tight.** Take $\beta = \eta M$ and a threshold just below $h$, namely $\theta = \lambda M|\Sigma|/K + 1$. Then the largest admissible $F$ satisfies $F/T \to 2/\lambda$ as $M, K/|\Sigma| \to \infty$. So the number of sound rounds is $T - dF \approx T(1 - 2d/\lambda)$, matching Corollary 4.4. The windows are disjoint, so the losses of the $d$ gadgets add up exactly and the union bound loses nothing. For $d = 1$ this recovers the tightness of Lemma 4.3.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Corollary 4.4 (p. 20), Lemma 4.3 (pp. 19-20; proof p. 32), Definition 4.1 (pp. 18-19)

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- Tightness of the union bound in Corollary 4.4. Take `d` label assignment gadgets side by side,
`h ∈ [1, M]` and `F` with `dF ≤ T`. Gadget `i ∈ [d]` runs all its labels at `h` during the window of
rounds `iF < t ≤ (i+1)F` and at `1` otherwise. Under the per-gadget budget condition `hros`, this is a
second-price sequence satisfying the `β`-approximate time-average RoS constraints, and for every
threshold `θ ∈ [1, h)` exactly `T − dF` rounds have every gadget's second highest multiplier at most
`θ`. -/
theorem corollary_4_4_union_tight (L : Type) [Fintype L] (hL : 2 ≤ Fintype.card L) (d : ℕ)
    (η M K h β : ℝ) (hη : 0 < η) (hK : 0 ≤ K) (h1 : 1 ≤ h) (hM : h ≤ M)
    (T F : ℕ) (hT : 1 ≤ T) (hdF : d * F ≤ T)
    (hros : (F : ℝ) * (η * ((h - 1) * (1 + K / Fintype.card L) - (M - 1))) ≤
      ((T : ℝ) - F) * (η * (M - 1)) + β * T) :
    ∃ (m : ℕ → Fin d × L → ℝ) (x : ℕ → Fin d × L → Fin d × Option L → ℝ),
      (labelGadgets d L η M K).IsSecondPriceSeq T β m x ∧
      (∀ t (i : Fin d) σ, m t (i, σ) = if (i : ℕ) * F < t ∧ t ≤ (i : ℕ) * F + F then h else 1) ∧
      ∀ θ : ℝ, 1 ≤ θ → θ < h →
        ((Finset.Icc 1 T).filter (fun t => ∀ i : Fin d,
          secondHighest (fun σ => m t (i, σ)) ≤ θ)).card = T - d * F := by
  sorry

end AutobidInapprox
