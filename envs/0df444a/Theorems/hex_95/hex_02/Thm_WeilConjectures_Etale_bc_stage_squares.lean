-- Prove2me | Theorems.hex_95.hex_02.Thm_WeilConjectures_Etale_bc_stage_squares
-- name    : WeilConjectures.Etale.bc_stage_squares
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T18:39:21.160999+00:00
-- url     : https://prove2.me/theorems/95021fdf-6746-5021-b36e-2317e8664ac6
-- title:
--   Cartesian squares between two base changes of an elementary fibration
-- statement:
--   An elementary fibration datum $D$ over a ring $B$ consists of a scheme $X$, a morphism $f:X\to\operatorname{Spec}B$ and a finite morphism $\pi:X\to\mathbb P^1_B$ over $\operatorname{Spec}B$. For a ring map $\varphi:B\to B'$, an open immersion $e:W\to X$ and an étale $j_0:W_0\to W$, write $X_{B'}$, $W_{B'}$, $W_{0,B'}$ for the base changes along $\operatorname{Spec}B'\to\operatorname{Spec}B$, and $R^qf'_!$ for $R^q$ of the proper projection $X_{B'}\to\operatorname{Spec}B'$ composed with extension by zero along $W_{B'}\to X_{B'}$. Let $\varphi_l:B\to B_l$, $\varphi_O:B\to B_O$ and $v:\operatorname{Spec}B_O\to\operatorname{Spec}B_l$ with $\operatorname{Spec}\varphi_O=\operatorname{Spec}\varphi_l\circ v$. Then there are maps $X_{B_O}\to X_{B_l}$, $W_{B_O}\to W_{B_l}$, $W_{0,B_O}\to W_{0,B_l}$, compatible with the projections to $X$, $W$, $W_0$, such that the squares over $v$, over $X_{B_O}\to X_{B_l}$ and over $W_{B_O}\to W_{B_l}$ are cartesian.
-- source:
--   Stacks Project, chapter Categories (chapter PDF compiled 2026-07-14), Section 6 (Fibre products), pasting of cartesian squares, p. 9–10. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d9.hex_35.Def_WeilConjectures_PoincareDuality_FundSuccCore

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.PoincareDuality.FundSucc WeilConjectures.P1Proper.ElemFib

theorem WeilConjectures.Etale.bc_stage_squares {B : Type} [CommRing B] (D : ElemFibData B)
    {W : Scheme.{0}} (e : W ⟶ D.X) {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) {Bl BO : Type} [CommRing Bl]
    [CommRing BO] (φl : B →+* Bl) (φO : B →+* BO) (v : Spec (.of BO) ⟶ Spec (.of Bl))
    (hv : Spec.map (CommRingCat.ofHom φO) = v ≫ Spec.map (CommRingCat.ofHom φl)) :
    ∃ (iP : bcP D φO ⟶ bcP D φl) (iW : bcW D e φO ⟶ bcW D e φl)
      (iW₀ : bcW₀ D e j₀ φO ⟶ bcW₀ D e j₀ φl),
      IsPullback iP (pullback.snd D.f (Spec.map (CommRingCat.ofHom φO)))
        (pullback.snd D.f (Spec.map (CommRingCat.ofHom φl))) v ∧
      IsPullback iW (bcE D e φO) (bcE D e φl) iP ∧
      IsPullback iW₀ (bcJ₀ D e j₀ φO) (bcJ₀ D e j₀ φl) iW ∧
      iP ≫ pullback.fst D.f _ = pullback.fst D.f _ ∧
      iW ≫ pullback.fst e _ = pullback.fst e _ ∧
      iW₀ ≫ pullback.fst j₀ _ = pullback.fst j₀ _ := by sorry
