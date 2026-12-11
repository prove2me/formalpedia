-- Prove2me | Theorems.hex_c0.hex_e5.Thm_FeldmanNissan2026_lemma_2_11
-- name    : FeldmanNissan2026.lemma_2_11
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:46:16.397779+00:00
-- url     : https://prove2.me/theorems/c0e56a9d-bc25-5887-87e5-ca42eaa3dcc6
-- title:
--   Lemma 2.11: leximin partitions are pairwise maximin
-- statement:
--   For $k\ge1$, a leximin $k$-partition $(X_1,\dots,X_k)$ of $S$ has $\min_i v(X_i)=\mu_v(k,S)$ and $v(X_i)\ge\mu_v(2,X_i\cup X_j)$ for all $i\ne j$.
-- source:
--   M. Feldman and Y. Nissan, Pairwise Maximin Share and Its Epistemic Relaxation: Improved Approximations and Impossibilities, arXiv:2612.06515v1 (2026), Lemma 2.11

import Definitions.hex_b1.hex_bd.Def_FeldmanNissan2026_Defs
import Mathlib

namespace FeldmanNissan2026

theorem lemma_2_11 {m k : ℕ} (hk : 1 ≤ k) (v : Fin m → ℝ) (S : Finset (Fin m))
    (Y : Fin m → Fin k) (hY : IsLeximin v S k Y) :
    (⨅ j, val v (part S Y j)) = muK v k S ∧
      ∀ i j, i ≠ j → mu2 v (part S Y i ∪ part S Y j) ≤ val v (part S Y i) := by sorry

end FeldmanNissan2026
