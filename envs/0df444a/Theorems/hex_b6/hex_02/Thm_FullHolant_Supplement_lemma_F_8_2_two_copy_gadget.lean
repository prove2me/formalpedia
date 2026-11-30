-- Prove2me | Theorems.hex_b6.hex_02.Thm_FullHolant_Supplement_lemma_F_8_2_two_copy_gadget
-- name    : FullHolant.Supplement.lemma_F_8_2_two_copy_gadget
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:52:15.024129+00:00
-- url     : https://prove2.me/theorems/b6021988-06bc-4738-87f3-1b63c8570d22
-- title:
--   Lemma F.8.2 — the two-copy gadget over a matching-product mountain has the EO entries $(ab,c_1,c_2,c_3,c_4,ab)$ of (F.32)
-- statement:
--   Let $d\ge3$ and let a height-$d$ mountain be
--   $$M=a\,\delta_{0^{2d}}+b\,\delta_{1^{2d}}+Q,\qquad Q(x)=\lambda\prod_{k=0}^{d-1}B_k\bigl(x_{(k,0)},x_{(k,1)}\bigr),$$
--   with $a,b,\lambda\ne0$. Each $B_k$ is a nonsingular anti-diagonal binary: $B_k(\alpha,\alpha)=0$ and $B_k(\alpha,\bar\alpha)\ne0$. The $2d$ variables are labelled by pairs $(k,\beta)$, $0\le k<d$, $\beta\in\{0,1\}$, so that the matching of $Q$ consists of the pairs $\{(k,0),(k,1)\}$. In the paper's labelling, $w_{2k}=(k,0)$ and $w_{2k+1}=(k,1)$.
--
--   Take two copies of $M$ with variables $x^{(1)}$ and $x^{(2)}$. Leave $(w_0,w_1)=((0,0),(0,1))$ external on the first copy and $(w_0,w_2)=((0,0),(1,0))$ external on the second. Join every other first-copy variable $r$ to the second-copy variable $\pi(r)$ by an $X$ edge, which forces $x^{(2)}_{\pi(r)}\ne x^{(1)}_r$. Here $\pi$ fixes $w_0$ and $w_{2d-1}$ and transposes $(w_1,w_2),(w_3,w_4),\dots,(w_{2d-3},w_{2d-2})$; in pair labels, $\pi(k,0)=(k-1,1)$ for $k\ge1$, $\pi(k,1)=(k+1,0)$ for $k<d-1$, and $\pi(d-1,1)=(d-1,1)$. For boundary values $e_0,e_1,f_0,f_1\in\{0,1\}$ the gadget's ordered boundary signature is
--   $$h(e_0e_1f_0f_1)=\sum_{\substack{x^{(1)}_{w_0}=e_0,\ x^{(1)}_{w_1}=e_1\\ x^{(2)}_{w_0}=f_0,\ x^{(2)}_{w_2}=f_1}}\ \prod_{r\notin\{w_0,w_1\}}\bigl[x^{(2)}_{\pi(r)}\ne x^{(1)}_r\bigr]\;M(x^{(1)})\,M(x^{(2)}).$$
--
--   **Claim (Equation (F.32)).** There are constants $c(e_0,f_0)\ne0$ such that for all boundary values
--   $$h(e_0e_1f_0f_1)=ab\,[e_0e_1f_0f_1=0011]+ab\,[e_0e_1f_0f_1=1100]+c(e_0,f_0)\,[e_1=\bar e_0,\ f_1=\bar f_0].$$
--   Thus $h$ is EO: it vanishes off the six weight-two strings. Its entries $(h_{0011},h_{0101},h_{0110},h_{1001},h_{1010},h_{1100})$ are $(ab,c_1,c_2,c_3,c_4,ab)$ with $c_1c_2c_3c_4\ne0$.
--
--   This is the gadget computation in Lemma F.8.2. Six supported weight-two strings exclude the class of products of two anti-diagonal binaries, which has four, and the supported triples make $\{h\}$ fail $\mathrm{EOTract}$.
--
--   **Formalization Note.** The variables are `Fin (m+3) × Bool` with $d=m+3$. The $X$-edge constraints are stated as a relation $E(r,s)$ that is the graph of $\pi$ on the internal first-copy variables, and $M$ is given through its defining equation. The nonvanishing of $a,b$ only matters for the entries $ab$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Lemma F.8.2, Equation (F.32), and its proof (variable bijection p fixing w_0, w_{2d−1} and transposing (w_1,w_2),…,(w_{2d−3},w_{2d−2}); external order (w_0^{(1)},w_1^{(1)},w_0^{(2)},w_2^{(2)})), pp. F-56–F-57 (PDF pp. 74–75).

import Mathlib

set_option autoImplicit false

open Finset

namespace FullHolant.Supplement

theorem lemma_F_8_2_two_copy_gadget (m : ℕ) (a b lam : ℂ) (B : Fin (m + 3) → Bool → Bool → ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hlam : lam ≠ 0)
    (hB0 : ∀ k α, B k α α = 0) (hB1 : ∀ k α, B k α (!α) ≠ 0)
    (M : (Fin (m + 3) × Bool → Bool) → ℂ)
    (hM : ∀ x, M x = a * (if x = (fun _ => false) then 1 else 0) +
      b * (if x = (fun _ => true) then 1 else 0) + lam * ∏ k, B k (x (k, false)) (x (k, true))) :
    ∃ c : Bool → Bool → ℂ, (∀ e f, c e f ≠ 0) ∧
      ∀ e0 e1 f0 f1 : Bool,
        (∑ x1 : Fin (m + 3) × Bool → Bool, ∑ x2 : Fin (m + 3) × Bool → Bool,
          if x1 (0, false) = e0 ∧ x1 (0, true) = e1 ∧ x2 (0, false) = f0 ∧ x2 (1, false) = f1 ∧
            (∀ r s : Fin (m + 3) × Bool, r ≠ (0, false) → r ≠ (0, true) →
              ((r.2 = false ∧ s.2 = true ∧ r.1.val = s.1.val + 1) ∨
               (r.2 = true ∧ s.2 = false ∧ s.1.val = r.1.val + 1) ∨
               (r = (Fin.last (m + 2), true) ∧ s = r)) → x2 s ≠ x1 r)
          then M x1 * M x2 else 0) =
        (if e0 = false ∧ e1 = false ∧ f0 = true ∧ f1 = true then a * b else 0) +
        (if e0 = true ∧ e1 = true ∧ f0 = false ∧ f1 = false then a * b else 0) +
        (if e1 = !e0 ∧ f1 = !f0 then c e0 f0 else 0) := by sorry

end FullHolant.Supplement
