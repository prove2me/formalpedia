-- Prove2me | Theorems.hex_da.hex_16.Thm_FoundationsML_MultiClass_ecoc_ova_allpairs_training_error_bound
-- name    : FoundationsML.MultiClass.ecoc_ova_allpairs_training_error_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T08:19:35.702475+00:00
-- url     : https://prove2.me/theorems/da161c02-f315-588c-b14b-5cdcbcf293bc
-- title:
--   Training error of one-vs-all ($\le \frac k2\bar\varepsilon/L(0)$) and all-pairs ($<2\bar\varepsilon/L(0)$) with loss-based decoding
-- statement:
--   This gives the training-error bounds for the one-versus-all and one-versus-one (all-pairs) reductions with loss-based decoding.
--
--   Let $k\ge2$ be the number of classes and $(x_1,y_1),\dots,(x_m,y_m)$ a sample with $m\ge1$. Let $L:\mathbb R\to[0,\infty)$ be a loss with $L(z)+L(-z)\ge2L(0)>0$.
--
--   1. **One-versus-all.** Let $f_1,\dots,f_k$ be the binary scorers, with code $M(r,s)=+1$ if $s=r$ and $-1$ otherwise. Let $h(x)$ minimize $\sum_sL(M(r,s)f_s(x))$ over $r$, and let $\bar\varepsilon=\frac1{mk}\sum_i\sum_sL(M(y_i,s)f_s(x_i))$. Then
--   $$
--   \frac1m\bigl|\{i:h(x_i)\neq y_i\}\bigr|\le\frac k2\cdot\frac{\bar\varepsilon}{L(0)} .
--   $$
--   2. **All-pairs.** Let $f_{(a,b)}$, $a<b$, be the $N=\binom k2$ pairwise scorers, with code $M(r,(a,b))=+1$ if $r=a$, $-1$ if $r=b$, and $0$ otherwise. Let $h$ be the loss-based decoder and $\bar\varepsilon=\frac1{mN}\sum_i\sum_{(a,b)}L(M(y_i,(a,b))f_{(a,b)}(x_i))$. Then
--   $$
--   \frac1m\bigl|\{i:h(x_i)\neq y_i\}\bigr|\le\frac{N}{(N-1)/2+1}\cdot\frac{\bar\varepsilon}{L(0)} ,
--   $$
--   and the factor $N/((N-1)/2+1)$ is less than $2$.
--
--   Thus the ratio between the training error and the scaled average binary loss can grow linearly in $k$ for the one-versus-all code, but stays below the constant $2$ for the all-pairs code. The bounds are the loss-based decoding bound $c\,\bar\varepsilon/(\rho L(0))$ specialized with the minimum distances $\rho=2$ and $\rho=(N-1)/2+1$ of these codes.
-- source:
--   Allwein, Schapire, Singer (2000), Reducing Multiclass to Binary: A Unifying Approach for Margin Classifiers, JMLR 1:113-141, https://www.jmlr.org/papers/volume1/allwein00a/allwein00a.pdf, Section 4, Theorem 1 and the discussion of ell/rho for the one-against-all and all-pairs codes, pp. 121-122; OVA/OVO of Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed.), Sections 9.4.1-9.4.3

import Mathlib

namespace FoundationsML.MultiClass

theorem ecoc_ova_allpairs_training_error_bound {X : Type*} {k m : ℕ} (hm : 0 < m) (hk : 2 ≤ k)
    (L : ℝ → ℝ) (hL0 : ∀ z, 0 ≤ L z) (hLsym : ∀ z, 2 * L 0 ≤ L z + L (-z)) (hLpos : 0 < L 0)
    (x : Fin m → X) (y : Fin m → Fin k) :
    (∀ (f : Fin k → X → ℝ) (h : X → Fin k),
      (∀ x' l, ∑ s, L ((if h x' = s then (1 : ℝ) else -1) * f s x') ≤
        ∑ s, L ((if l = s then (1 : ℝ) else -1) * f s x')) →
      ((Finset.univ.filter fun i => h (x i) ≠ y i).card : ℝ) / m ≤
        ((k : ℝ) / 2) * ((1 / ((m : ℝ) * k)) *
          ∑ i, ∑ s, L ((if y i = s then (1 : ℝ) else -1) * f s (x i))) / L 0) ∧
    (∀ (f : {p : Fin k × Fin k // p.1 < p.2} → X → ℝ) (h : X → Fin k),
      (∀ x' l, ∑ s, L ((if h x' = s.1.1 then (1 : ℝ) else if h x' = s.1.2 then -1 else 0) *
          f s x') ≤
        ∑ s, L ((if l = s.1.1 then (1 : ℝ) else if l = s.1.2 then -1 else 0) * f s x')) →
      ((Finset.univ.filter fun i => h (x i) ≠ y i).card : ℝ) / m ≤
        ((k.choose 2 : ℝ) / (((k.choose 2 : ℕ) - 1 : ℝ) / 2 + 1)) *
          ((1 / ((m : ℝ) * (k.choose 2 : ℕ))) *
            ∑ i, ∑ s, L ((if y i = s.1.1 then (1 : ℝ) else if y i = s.1.2 then -1 else 0) *
              f s (x i))) / L 0) := by sorry

end FoundationsML.MultiClass
