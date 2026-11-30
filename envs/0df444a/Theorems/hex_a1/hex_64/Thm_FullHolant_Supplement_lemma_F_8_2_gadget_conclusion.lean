-- Prove2me | Theorems.hex_a1.hex_64.Thm_FullHolant_Supplement_lemma_F_8_2_gadget_conclusion
-- name    : FullHolant.Supplement.lemma_F_8_2_gadget_conclusion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:10:27.583987+00:00
-- url     : https://prove2.me/theorems/a1641afc-4a2b-4839-ac16-3b6ca885e192
-- title:
--   Lemma F.8.2 — the two-copy output is EO with all six central entries nonzero, $h_{0011}=h_{1100}=ab$, and is not a product of two anti-diagonal binaries
-- statement:
--   Let $d\ge3$ and let
--   $$M=a\,\delta_{0^{2d}}+b\,\delta_{1^{2d}}+\lambda\prod_{k=0}^{d-1}B_k\bigl(x_{(k,0)},x_{(k,1)}\bigr),\qquad a,b,\lambda\ne0,$$
--   be a height-$d$ mountain whose central restriction is a product of nonsingular anti-diagonal binaries $B_k$ on the perfect matching $\{(k,0),(k,1)\}$. Let $h:\{0,1\}^4\to\mathbb C$ be the ordered boundary signature of the two-copy gadget of Lemma F.8.2. The first copy has $(w_0,w_1)$ external and the second has $(w_0,w_2)$ external, in the order $(w^{(1)}_0,w^{(1)}_1,w^{(2)}_0,w^{(2)}_2)$. The remaining variables are joined by $X$ edges along the bijection that fixes $w_0,w_{2d-1}$ and transposes $(w_1,w_2),\dots,(w_{2d-3},w_{2d-2})$. Then:
--   1. $h$ is EO with full central support: $h(e)\ne0$ if and only if $\mathrm{wt}(e)=2$;
--   2. $h_{0011}=h_{1100}=ab$;
--   3. $h$ is not a tensor product of two anti-diagonal binaries: for every ordering $\sigma$ of the four variables and all $g_1,g_2$ with $g_i(0,0)=g_i(1,1)=0$,
--   $$h\ne g_1(x_{\sigma(0)},x_{\sigma(1)})\,g_2(x_{\sigma(2)},x_{\sigma(3)}).$$
--
--   This is the complete conclusion of Lemma F.8.2 for the gadget constructed in its proof. A matching-product central restriction thus yields an EO quaternary signature outside the matching-product class. Its support contains the triples $1100\oplus1010\oplus0110=0000$ and $0011\oplus0101\oplus1001=1111$, which defeat $\mathrm{EOTract}$.
--
--   **Formalization Note.** Variables are labelled by `Fin (m+3) × Bool` with $d=m+3$. The gadget sum is the one in `lemma_F_8_2_two_copy_gadget`, with boundary $(e_0,e_1,e_2,e_3)$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Lemma F.8.2 (statement: Eq. (F.32), 'The signature h is not a tensor product of two nonsingular anti-diagonal binaries') and its proof, pp. F-56–F-57 (PDF pp. 74–75).

import Mathlib

set_option autoImplicit false

open Finset

namespace FullHolant.Supplement

theorem lemma_F_8_2_gadget_conclusion (m : ℕ) (a b lam : ℂ) (B : Fin (m + 3) → Bool → Bool → ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hlam : lam ≠ 0)
    (hB0 : ∀ k α, B k α α = 0) (hB1 : ∀ k α, B k α (!α) ≠ 0)
    (M : (Fin (m + 3) × Bool → Bool) → ℂ)
    (hM : ∀ x, M x = a * (if x = (fun _ => false) then 1 else 0) +
      b * (if x = (fun _ => true) then 1 else 0) + lam * ∏ k, B k (x (k, false)) (x (k, true)))
    (h : (Fin 4 → Bool) → ℂ)
    (hh : ∀ e : Fin 4 → Bool, h e =
      ∑ x1 : Fin (m + 3) × Bool → Bool, ∑ x2 : Fin (m + 3) × Bool → Bool,
          if x1 (0, false) = e 0 ∧ x1 (0, true) = e 1 ∧ x2 (0, false) = e 2 ∧ x2 (1, false) = e 3 ∧
            (∀ r s : Fin (m + 3) × Bool, r ≠ (0, false) → r ≠ (0, true) →
              ((r.2 = false ∧ s.2 = true ∧ r.1.val = s.1.val + 1) ∨
               (r.2 = true ∧ s.2 = false ∧ s.1.val = r.1.val + 1) ∨
               (r = (Fin.last (m + 2), true) ∧ s = r)) → x2 s ≠ x1 r)
          then M x1 * M x2 else 0) :
    (∀ e : Fin 4 → Bool, h e ≠ 0 ↔ (univ.filter (fun k => e k = true)).card = 2) ∧
    h ![false, false, true, true] = a * b ∧ h ![true, true, false, false] = a * b ∧
    (∀ (σ : Equiv.Perm (Fin 4)) (g₁ g₂ : Bool → Bool → ℂ),
        g₁ false false = 0 → g₁ true true = 0 → g₂ false false = 0 → g₂ true true = 0 →
        h ≠ fun x => g₁ (x (σ 0)) (x (σ 1)) * g₂ (x (σ 2)) (x (σ 3))) := by sorry

end FullHolant.Supplement
