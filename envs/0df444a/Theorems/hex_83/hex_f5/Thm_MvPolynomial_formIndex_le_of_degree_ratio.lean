-- Prove2me | Theorems.hex_83.hex_f5.Thm_MvPolynomial_formIndex_le_of_degree_ratio
-- name    : MvPolynomial.formIndex_le_of_degree_ratio
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-12T06:51:42.355872+00:00
-- url     : https://prove2.me/theorems/83f52586-a910-5cf0-b321-d3e7af158f34
-- title:
--   A generalized Roth lemma for indices along linear forms
-- statement:
--   Let $K$ be a number field. Take $m+1$ blocks, each of $n+1$ variables, with $n\ge1$ and $m\ge0$. Fix positive integer degree bounds $d_0,\ldots,d_m$ and $0<\sigma\le1/2$ with $d_{h+1}\le\sigma d_h$ for every $h<m$. Let $P$ be a nonzero multihomogeneous polynomial of block degrees $r_h\le d_h$, allowing $r_h=0$. Choose a nonzero linear form in each block with coefficient tuple $M_h$. Write $h_K$ for logarithmic height over $K$. Suppose that for every block $h$,
--
--   $$
--   n\sigma^{-1}\bigl(h_K(P)+4(m+1)d_0[K\colon\mathbb Q]\bigr)\le d_h h_K(M_h).
--   $$
--
--   The index of $P$ along these forms, with weight $1/d_h$ on the chosen form in block $h$, is at most $2(m+1)\sigma^{(1/2)^m}$. Equivalently the index is the minimum weighted degree of a nonzero monomial after using each chosen form as a coordinate and giving the other coordinates weight zero. When $m=0$ there is no consecutive degree condition.
-- source:
--   Ralf Stephan, Subspace Theorems, MvPolynomial.formIndex_le_of_degree_ratio, https://github.com/rwst/Subspace-Theorems/blob/c98e05fbc89b07c4fca5f45e9a1d0bf7ac97c0ba/DiophantineApproximation/GeneralizedRothLemma.lean (Apache 2.0). Adapted to Lean 4.33.1 with the imported height definitions. Part of the proof of the integer-vector subspace theorem https://prove2.me/theorems/fce873f8-d594-4fb4-8f8a-e6c58c6ee72d.

import Definitions.hex_0e.hex_46.Def_Stephan_subspace_height_data

set_option autoImplicit false

section

noncomputable section

open Finset Height AdmissibleAbsValues

open scoped ENNReal

namespace MvPolynomial

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

section Main

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι]

theorem formIndex_le_of_degree_ratio {n m : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1)
    {d : Fin (m + 1) → ℕ} (hd1 : ∀ h, 1 ≤ d h)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2)
    (hratio : ∀ h : Fin m, (d h.succ : ℝ) ≤ σ * d h.castSucc)
    {r : Fin (m + 1) → ℕ} {P : MvPolynomial (Fin (m + 1) × ι) K} (hP0 : P ≠ 0)
    (hP : IsMultiHomogeneous r P) (hrd : ∀ h, r h ≤ d h)
    {M : Fin (m + 1) → ι → K} (hM : ∀ h, M h ≠ 0)
    (hheight : ∀ h, (n : ℝ) * σ⁻¹ * (P.logHeight + 4 * (m + 1) * d 0 * totalWeight K)
      ≤ d h * Height.logHeight (M h)) :
    formIndex (fun h ↦ (d h : ℝ)) M P
      ≤ ENNReal.ofReal (2 * ((m : ℝ) + 1) * σ ^ ((1 / 2 : ℝ) ^ m)) := by sorry

end Main

end MvPolynomial

end

end
