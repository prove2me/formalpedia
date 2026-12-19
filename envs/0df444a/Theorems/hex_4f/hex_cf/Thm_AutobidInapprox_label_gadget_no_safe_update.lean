-- Prove2me | Theorems.hex_4f.hex_cf.Thm_AutobidInapprox_label_gadget_no_safe_update
-- name    : AutobidInapprox.label_gadget_no_safe_update
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:54:02.61177+00:00
-- url     : https://prove2.me/theorems/4fcf85b6-64f0-5546-b516-c9a6ac9b3d6e
-- title:
--   Lemma 4.8's preconditions fail for every label autobidder
-- statement:
--   This theorem shows that the preconditions of Lemma 4.8 cannot be met by any label autobidder of the reductions in Section 4. So Lemma 4.8, and with it Claim A.1, does not produce responsive learning sequences on the reduction instances themselves.
--
--   Lemma 4.8 requires each autobidder $i$ to use an update function $\psi_i$ that is nondecreasing with values in $[1,M]$, satisfies $\psi_i(s')=m_{\mathrm{safe},i}$ for every $s'<1$, and satisfies $\psi_i(1+s)\ge\min\{M,(1+cs)m_{\mathrm{safe},i}\}$ for $s>0$.
--
--   **Statement.**
--
--   1. Let $M\ge1$. Suppose autobidder $i$ values item $j$ at $v_{ij}\ge0$, some other autobidder $\tau$ satisfies $M\,v_{\tau j}=v_{ij}$, and every other autobidder values $j$ at most $v_{ij}$. Then for every $\mu$ and $c$, no update function $\psi$ satisfies the preconditions of Lemma 4.8 for autobidder $i$.
--   2. In particular, in the label assignment gadget (equation (5), Table 1) with $|\Sigma|\ge2$ labels, $\eta\ge0$ and $M\ge1$, no label autobidder admits such an update function.
--
--   The reason is that these autobidders have $m_{\mathrm{safe}}=0$ (`msafe_zero_of_matching`), while the preconditions force $\psi(s')=m_{\mathrm{safe}}\ge1$. The same holds in the full instances of Theorems 4.5 and 4.9, which contain the label assignment gadgets. This complements the observation that Lemma 4.8 needs $m_{\mathrm{safe},i}\ge1$ for every autobidder. Theorem 4.9 itself is unaffected, since it is stated in terms of Definition 4.7 and not of the update rules.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Lemma 4.8 (p. 21), Claim A.1 (p. 34), Definitions 4.6-4.7 (pp. 20-21); label assignment gadget equation (5) and Table 1 (p. 12)

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_c3.hex_f0.Def_AutobidInapprox_UpdateRules

noncomputable section
open Classical ENNReal

namespace AutobidInapprox

/-- **Lemma 4.8 does not apply to label autobidders** (arXiv:2602.09110v1, Lemma 4.8, p. 21, and
Claim A.1). The preconditions of Lemma 4.8 require an update function `ψ` with values in `[1, M]`
and `ψ(s') = m_{safe,i}` for `s' < 1`.
1. In any instance with `M ≥ 1`, if autobidder `i` has a competitor `τ` with `M·v_{τj} = v_{ij} ≥ 0`
   on some item `j`, and every other autobidder values `j` at most `v_{ij}`, then no update
   function satisfies these preconditions for `i`, whatever `μ` and `c`.
2. In particular, no label autobidder of the label assignment gadget (`|Σ| ≥ 2`) admits such an
   update function. -/
theorem label_gadget_no_safe_update :
    (∀ {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (i τ : N) (j : S),
      τ ≠ i → 1 ≤ I.M → 0 ≤ I.val i j → I.M * I.val τ j = I.val i j →
      (∀ k, k ≠ i → k ≠ τ → I.val k j ≤ I.val i j) →
      ∀ (μ c : ℝ) (ψ : ℝ≥0∞ → ℝ), ¬ IsSafeUpdate I.M (I.msafe μ i) c ψ) ∧
    ∀ (L : Type) [Fintype L], 2 ≤ Fintype.card L → ∀ (η M K : ℝ), 0 ≤ η → 1 ≤ M →
      ∀ (σ : L) (μ c : ℝ) (ψ : ℝ≥0∞ → ℝ),
        ¬ IsSafeUpdate M ((labelGadget L η M K).msafe μ σ) c ψ := by
  sorry

end AutobidInapprox
