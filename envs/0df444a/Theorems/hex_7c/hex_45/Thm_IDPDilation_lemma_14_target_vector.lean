-- Prove2me | Theorems.hex_7c.hex_45.Thm_IDPDilation_lemma_14_target_vector
-- name    : IDPDilation.lemma_14_target_vector
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:38:19.207951+00:00
-- url     : https://prove2.me/theorems/7c45778e-2cf9-55c9-8d51-dc7c1b14b0b4
-- title:
--   Lemma 14 of [Lig26]: the rounded errors sum to the integer target $\ell p$
-- statement:
--   Let $\ell\ge1$, let $v\in\mathbb Z^r$, and let $w^1,\dots,w^\ell\in\mathbb Z^r$ satisfy $w^1+\dots+w^\ell=v$. Write
--
--   $$e^l=w^l-\tfrac1\ell v,\qquad p=\Big\lfloor-\tfrac1\ell v\Big\rfloor+\tfrac1\ell v$$
--
--   (coordinatewise floors). Then, in every coordinate $c$:
--
--   1. the rounded errors sum to the target: $$\sum_{l=1}^{\ell}\lfloor e^l_c\rfloor=v_c+\ell\Big\lfloor-\tfrac{v_c}{\ell}\Big\rfloor ;$$
--   2. this integer equals $\ell p_c$, so $\ell p\in\mathbb Z^r$;
--   3. $-\ell<\ell p_c\le0$.
--
--   In the proof of Lemma 14 of [Lig26], items 1–2 are the identity $Z\mu_i=\lfloor e^1_i\rfloor+\dots+\lfloor e^\ell_i\rfloor=\ell p$. This identity makes the multiplicity vector $\mu_i$ of the rounded errors a valid input to Lemma 25, with an integral target vector $\ell p$ that is the same for every brick $i$. Item 3 records where this target lies; the error vector $p$ itself lies in $(-1,0]^r$.
--
--   **Formalization Note** Everything is stated for one coordinate $c$; floors are `Int.floor` on $\mathbb R$.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix B, pp. 34-35, proof of Lemma 14: 'Let ℓ = kN'. ... denote p = ⌊−(1/ℓ)v⌋ + (1/ℓ)v. For multiplicity k and target vector ℓp ∈ Z^r, Lemma 25 provides a decomposition ... [v; x_i] = [w^1_i; y^1_i] + ··· + [w^ℓ_i; y^ℓ_i] ... For each i ∈ [n], we verify that Zµ_i = ⌊e^1_i⌋ + ··· + ⌊e^ℓ_i⌋ = e^1_i + ··· + e^ℓ_i + ℓp = ℓp.'

import Mathlib

namespace IDPDilation

theorem lemma_14_target_vector {r ℓ : ℕ} (hℓ : 1 ≤ ℓ) (v : Fin r → ℤ) (w : Fin ℓ → Fin r → ℤ)
    (hw : ∑ l, w l = v) (c : Fin r) :
    ∑ l, ⌊(w l c : ℝ) - (v c : ℝ) / ℓ⌋ = v c + (ℓ : ℤ) * ⌊-(v c : ℝ) / ℓ⌋ ∧
    (((v c + (ℓ : ℤ) * ⌊-(v c : ℝ) / ℓ⌋ : ℤ) : ℝ) = (ℓ : ℝ) * ((⌊-(v c : ℝ) / ℓ⌋ : ℝ) + (v c : ℝ) / ℓ)) ∧
    -(ℓ : ℤ) < v c + (ℓ : ℤ) * ⌊-(v c : ℝ) / ℓ⌋ ∧ v c + (ℓ : ℤ) * ⌊-(v c : ℝ) / ℓ⌋ ≤ 0 := by sorry

end IDPDilation
