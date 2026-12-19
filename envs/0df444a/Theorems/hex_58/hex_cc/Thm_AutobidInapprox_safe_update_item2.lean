-- Prove2me | Theorems.hex_58.hex_cc.Thm_AutobidInapprox_safe_update_item2
-- name    : AutobidInapprox.safe_update_item2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:41:12.188871+00:00
-- url     : https://prove2.me/theorems/58cca6f6-904d-5041-8db3-26d460de0dd7
-- title:
--   Safe update rules keep multipliers at least $m_{\mathrm{safe}}$ (Item 2 of Definition 4.7)
-- statement:
--   The proof of [Lemma 4.8](p2m:theorem/09a44dfb-fe51-5d8f-98c9-6a3b6495b41e) (Section A.3) opens with "The fact that each autobidder $i\in[n]$ is $\mu$-pacing undominated follows by definition", i.e. Item 2 of Definition 4.7: $m_i^{(t)}\ge m_{\mathrm{safe},i}$ in every round. This lemma spells that step out.
--
--   Let $\psi:[0,\infty]\to\mathbb R$ satisfy the preconditions of Lemma 4.8:
--
--   1. $\psi$ is nondecreasing with values in $[1,M]$;
--   2. $\psi(s')=m_{\mathrm{safe}}$ for $s'<1$;
--   3. $\psi(1+s)\ge\min\{M,(1+cs)m_{\mathrm{safe}}\}$ for $s>0$.
--
--   Then:
--
--   1. $m_{\mathrm{safe}}\le\psi(r)\le M$ for every ratio $r\in[0,\infty]$, because $\psi(r)\ge\psi(0)=m_{\mathrm{safe}}$;
--   2. if the multipliers start at $m^{(1)}\ge m_{\mathrm{safe}}$ and follow the update rule $m^{(t+1)}=\psi(r^{(t)})$ for $1\le t<T$, then $m^{(t)}\ge m_{\mathrm{safe}}$ for every round $t\in[T]$.
--
--   Together with [the window step](p2m:theorem/1f0fe4f7-6d83-5c61-a079-1d26499c57f2) (Item 3) and [the single-bad-round step](p2m:theorem/651a787e-49ab-5a42-9314-facda881b9cf) (Item 1, RoS with $O_T(1/T)$ slack), this covers the three items of Definition 4.7 verified in Lemma 4.8.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Section A.3 (p. 33), proof of Lemma 4.8, first sentence: 'The fact that each autobidder i is mu-pacing undominated follows by definition'

import Mathlib
import Definitions.hex_c3.hex_f0.Def_AutobidInapprox_UpdateRules
noncomputable section
open Classical ENNReal

namespace AutobidInapprox
/-- **Item 2 of Definition 4.7 for safe update rules** (arXiv:2602.09110v1, proof of Lemma 4.8, p. 33:
"The fact that each autobidder is `μ`-pacing undominated follows by definition"). If `ψ` satisfies
the preconditions of Lemma 4.8 then `m_safe ≤ ψ(r) ≤ M` for every ratio `r ∈ [0, ∞]`; hence
multipliers that start at `m^{(1)} ≥ m_safe` and follow `m^{(t+1)} = ψ(r^{(t)})` satisfy
`m^{(t)} ≥ m_safe` in every round `t ∈ [T]`. -/
theorem safe_update_item2 (M ms c : ℝ) (ψ : ℝ≥0∞ → ℝ) (hψ : IsSafeUpdate M ms c ψ)
    (T : ℕ) (r : ℕ → ℝ≥0∞) (m : ℕ → ℝ) (h1 : ms ≤ m 1)
    (hupd : ∀ t, 1 ≤ t → t < T → m (t + 1) = ψ (r t)) :
    (∀ q, ms ≤ ψ q ∧ ψ q ≤ M) ∧ ∀ t ∈ Finset.Icc 1 T, ms ≤ m t := by
  sorry
end AutobidInapprox
