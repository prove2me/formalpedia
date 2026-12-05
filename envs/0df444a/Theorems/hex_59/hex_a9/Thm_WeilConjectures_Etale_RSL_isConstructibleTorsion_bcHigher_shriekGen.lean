-- Prove2me | Theorems.hex_59.hex_a9.Thm_WeilConjectures_Etale_RSL_isConstructibleTorsion_bcHigher_shriekGen
-- name    : WeilConjectures.Etale.RSL.isConstructibleTorsion_bcHigher_shriekGen
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T18:39:08.576346+00:00
-- url     : https://prove2.me/theorems/59a9fd3d-fc5d-5166-9092-087b8dc3a0c0
-- title:
--   Constructibility of $R^qf'_!(j_!\Lambda)$ on a relative curve
-- statement:
--   An elementary fibration datum $D$ over a ring $B$ consists of a scheme $X$, a morphism $f:X\to\operatorname{Spec}B$ and a finite morphism $\pi:X\to\mathbb P^1_B$ over $\operatorname{Spec}B$. For a ring map $\varphi:B\to B'$, an open immersion $e:W\to X$ and an étale $j_0:W_0\to W$, write $X_{B'}$, $W_{B'}$, $W_{0,B'}$ for the base changes along $\operatorname{Spec}B'\to\operatorname{Spec}B$, and $R^qf'_!$ for $R^q$ of the proper projection $X_{B'}\to\operatorname{Spec}B'$ composed with extension by zero along $W_{B'}\to X_{B'}$. For an étale $j:V\to U$ and a prime $\ell$, $\Lambda_j=j_!j^*\Lambda$ with $\Lambda=\mathbb Z/\ell^{\nu+1}$; for $g$ étale over $V$, $\Lambda_{j\circ g}\to\Lambda_j$ is the induced map (the counit of $g_!\dashv g^*$). Let $K$ be perfect with $\ell\neq 0$ in $K$, $W$ affine, $\varphi:B\to C$ with $C$ a finitely generated $K$-algebra, and $j:V\to W_C$ étale with $V$ affine. Then $R^qf'_!\Lambda_j$ is a constructible torsion sheaf on $\operatorname{Spec}C$ for all $q,\nu$.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Théorie des topos et cohomologie étale des schémas, tome 3, re-edition (Exposés IX–XIX), Exposé XVII, 5.3.6, PDF p. 235. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d9.hex_35.Def_WeilConjectures_PoincareDuality_FundSuccCore

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.P1Proper.ElemFib WeilConjectures.PoincareDuality.FundSucc

theorem WeilConjectures.Etale.RSL.isConstructibleTorsion_bcHigher_shriekGen (ℓ : ℕ) [Fact ℓ.Prime]
    {K : Type} [Field K] [PerfectField K] (hℓ : (ℓ : K) ≠ 0) {B : Type} [CommRing B]
    (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e] [IsAffine W]
    {C : Type} [CommRing C] [Algebra K C] [Algebra.FiniteType K C] (φ : B →+* C)
    {V : Scheme.{0}} (j : V ⟶ bcW D e φ) [Etale j] [IsAffine V] (ν q : ℕ) :
    IsConstructibleTorsion ((bcHigher D e φ q).obj (WeilConjectures.PoincareDuality.shriekGen ℓ j ν)) := by sorry
