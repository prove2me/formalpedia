-- Prove2me | Theorems.hex_7c.hex_d0.Thm_FullHolant_Supplement_lemma_F_6_18_odd_converse
-- name    : FullHolant.Supplement.lemma_F_6_18_odd_converse
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:23:02.304809+00:00
-- url     : https://prove2.me/theorems/7cd0306c-b803-5e92-9e8f-17f0ff6226f0
-- title:
--   Proposition F.6.18 (converse, odd parity) — arrays of the forms (F.23)/(F.24) satisfy all phase and reflection relations
-- statement:
--   This is the converse part of Proposition F.6.18 (Dihedral quaternary classification) for odd Walsh parity, stated at the level of the coefficient relations.
--
--   Let $N\ge3$ be odd and write $\mu_N$ for the $N$-th roots of unity. For a quaternary Walsh tensor $\tilde q$ supported on odd Hamming weight, write $u_a=\tilde q(e_a)$ and $v_a=\tilde q(\mathbf 1_4\oplus e_a)$ for $a\in[4]$. Fix distinct $k,l\in[4]$, let $\rho\in\mathbb C$ and $\delta,\gamma\in\mu_N$, and suppose the pairs $(u_m,v_m)$ with $m\notin\{k,l\}$ vanish and
--   $$(u_k,v_k)=\rho\,(1,\delta),\qquad (u_l,v_l)\in\bigl\{(0,0),\ \rho\,(-\gamma,-\delta\gamma^{-1})\bigr\}.$$
--   The first choice for $(u_l,v_l)$ is the one-pair form (F.23), the second the two-pair form (F.24) with $x=e_k$ and $y=e_l$.
--
--   Then all phase and reflection contraction conditions hold, that is,
--   $$R_N(u_a,v_b,u_b,v_a)\quad(a\ne b),\qquad R_N(u_j,u_i,v_i,v_j)\quad(i\ne j).$$
--   Here $R_N(a,b,c,d)$ means that, for some $\alpha\in\mu_N$, either $c=-\alpha a$ and $d=-\alpha b$, or $b=c=0$ and $d=\alpha a$, or $a=d=0$ and $c=\alpha b$.
--
--   These are the relations that phase contractions $K^+(s)$ and reflection contractions $K^-(s)$ impose on an odd-parity quaternary, through the contraction matrices of Section F.6.5.2 and Lemma F.6.13. The statement thus verifies the sentence "conversely, every Walsh coefficient array in Equations (F.23) and (F.24) satisfies the stated contraction condition under all phase and reflection contractions" for odd parity.
--
--   **Formalization Note.** The coordinates are `u v : Fin 4 → ℂ`, and $\mu_N$-membership is written as $\alpha^N=1$. The scalar $\rho$ may be zero, in which case all relations hold trivially.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Proposition F.6.18 ('Conversely, every Walsh coefficient array in Equations (F.23) and (F.24) satisfies the stated contraction condition under all phase and reflection contractions.') and its proof ('Substitution gives Equations (F.23) and (F.24) and proves their converse, including zeros.'), p.F-42 (PDF p.60); odd-parity relations R_N(u_k,v_l,u_l,v_k), R_N(u_j,u_i,v_i,v_j) of Section F.6.5.2, p.F-41.

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_6_18_odd_converse (N : ℕ) (hN : Odd N) (u v : Fin 4 → ℂ) (k l : Fin 4) (hkl : k ≠ l)
    (ρ δ γ : ℂ) (hδ : δ ^ N = 1) (hγ : γ ^ N = 1)
    (hk : u k = ρ ∧ v k = ρ * δ) (hzero : ∀ m, m ≠ k → m ≠ l → u m = 0 ∧ v m = 0)
    (hl : (u l = 0 ∧ v l = 0) ∨ (u l = ρ * (-γ) ∧ v l = ρ * (-(δ * γ⁻¹)))) :
    (∀ a b : Fin 4, a ≠ b → ∃ α : ℂ, α ^ N = 1 ∧
      ((u b = -α * u a ∧ v a = -α * v b) ∨ (v b = 0 ∧ u b = 0 ∧ v a = α * u a) ∨
        (u a = 0 ∧ v a = 0 ∧ u b = α * v b))) ∧
    (∀ i j : Fin 4, i ≠ j → ∃ α : ℂ, α ^ N = 1 ∧
      ((v i = -α * u j ∧ v j = -α * u i) ∨ (u i = 0 ∧ v i = 0 ∧ v j = α * u j) ∨
        (u j = 0 ∧ v j = 0 ∧ v i = α * u i))) := by sorry

end FullHolant.Supplement
