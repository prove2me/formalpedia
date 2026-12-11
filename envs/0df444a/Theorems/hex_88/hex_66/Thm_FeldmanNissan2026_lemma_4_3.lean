-- Prove2me | Theorems.hex_88.hex_66.Thm_FeldmanNissan2026_lemma_4_3
-- name    : FeldmanNissan2026.lemma_4_3
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:47:42.566153+00:00
-- url     : https://prove2.me/theorems/8866f612-fb33-5b29-b0ca-1567a9685d90
-- title:
--   Lemma 4.3: PMMS from $\beta$-EFX
-- statement:
--   Let $v\ge0$, $\beta\in[2/3,1]$, $X$ a $\beta$-EFX allocation, $i\ne j$, $g$ a least-valued (by $i$) good of $X_j$. If $X_i$ has a good $h$ with $v_i(h)\ge\beta v_i(X_j\setminus\{g\})$, or two goods each worth at least $v_i(g)$, then $v_i(X_i)\ge\frac{5\beta}{3(1+\beta)}\mu_i(2,X_i\cup X_j)$.
-- source:
--   M. Feldman and Y. Nissan, Pairwise Maximin Share and Its Epistemic Relaxation: Improved Approximations and Impossibilities, arXiv:2612.06515v1 (2026), Lemma 4.3

import Definitions.hex_b1.hex_bd.Def_FeldmanNissan2026_Defs
import Mathlib

namespace FeldmanNissan2026

theorem lemma_4_3 {m n : ℕ} (v : Fin n → Fin m → ℝ) (hv : Nonneg v) (X : Fin m → Fin n) (β : ℝ)
    (hβ1 : 2 / 3 ≤ β) (hβ2 : β ≤ 1) (hX : IsEFX v β X) (i j : Fin n) (hij : i ≠ j) (g : Fin m)
    (hg : g ∈ bundle X j) (hmin : ∀ g' ∈ bundle X j, v i g ≤ v i g')
    (hc : (∃ h ∈ bundle X i, β * val (v i) ((bundle X j).erase g) ≤ v i h) ∨
      (∃ h₁ ∈ bundle X i, ∃ h₂ ∈ bundle X i, h₁ ≠ h₂ ∧ v i g ≤ v i h₁ ∧ v i g ≤ v i h₂)) :
    5 * β / (3 * (1 + β)) * mu2 (v i) (bundle X i ∪ bundle X j) ≤ val (v i) (bundle X i) := by sorry

end FeldmanNissan2026
