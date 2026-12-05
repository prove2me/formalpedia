-- Prove2me | Theorems.hex_50.hex_16.Thm_WeilConjectures_Etale_relativeChartData_fibre
-- name    : WeilConjectures.Etale.relativeChartData_fibre
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:58:23.183155+00:00
-- url     : https://prove2.me/theorems/5016e0bb-8eff-5eae-b0aa-cd5aa3a9156a
-- title:
--   Fibre of a pair of relative charts and of their models at a $K$-point of the base
-- statement:
--   Let $K$ be a field, $A$ a finitely generated $K$-algebra, $\varphi:A\to K$ a $K$-algebra map (a $K$-point $s$), $X$ Noetherian, $f:X\to\operatorname{Spec}A$ smooth of relative dimension $d$, $u,v:X\to\mathbb A^d_A$ flat quasi-finite charts of finite presentation over $f$ with finite models $a_u,a_v$, locally projective models $C,C'$ of $\mathbb A^d_A$ and $c$ of $f$. Then there exist a Noetherian scheme $X_s$ with $v_X:X_s\to X$, charts $u_s,v_s:X_s\to\mathbb A^d_K$ (flat, quasi-finite, finite presentation) over $f_s:X_s\to\operatorname{Spec}K$ smooth of relative dimension $d$, and models $a_{u,s},a_{v,s}$ (finite, locally projective), $C_s,C'_s$ and $c_s$ (locally projective) of the corresponding maps over $K$, such that both squares of each model (the open part and the proper part) are cartesian over $\operatorname{Spec}(\varphi)$, i.e. everything is the base change along $s$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 b), p. 359 (reduction by base change to an algebraically closed field). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4b.hex_d8.Def_WeilConjectures_PoincareDuality_TraceFKQfTrace

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

theorem WeilConjectures.Etale.relativeChartData_fibre {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (φ : A →ₐ[K] K) (d : ℕ) {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (u v : X ⟶ Spec (.of (MvPolynomial (Fin d) A)))
    [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    [Flat v] [LocallyOfFinitePresentation v] [LocallyQuasiFinite v]
    {f : X ⟶ Spec (.of A)} [SmoothOfRelativeDimension d f]
    (hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) = f)
    (hv : v ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) = f)
    (au : Model u) [IsFinite au.p] (av : Model v) [IsFinite av.p]
    (C C' : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))))
    (hC : LocallyProjective K C.p) (hC' : LocallyProjective K C'.p)
    (c : Model f) (hc : LocallyProjective K c.p) :
    ∃ (Xs : Scheme.{0}) (vX : Xs ⟶ X) (us vs : Xs ⟶ Spec (.of (MvPolynomial (Fin d) K)))
      (fs : Xs ⟶ Spec (.of K)) (aus : Model us) (avs : Model vs)
      (Cs C's : Model (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K)))))
      (cs : Model fs) (vPu : aus.P ⟶ au.P) (vPv : avs.P ⟶ av.P) (vPC : Cs.P ⟶ C.P) (vPC' : C's.P ⟶ C'.P)
      (vPc : cs.P ⟶ c.P),
      TopologicalSpace.NoetherianSpace Xs ∧
      Flat us ∧ LocallyOfFinitePresentation us ∧ LocallyQuasiFinite us ∧
      Flat vs ∧ LocallyOfFinitePresentation vs ∧ LocallyQuasiFinite vs ∧
      SmoothOfRelativeDimension d fs ∧
      IsFinite aus.p ∧ LocallyProjective K aus.p ∧ IsFinite avs.p ∧ LocallyProjective K avs.p ∧
      LocallyProjective K Cs.p ∧ LocallyProjective K C's.p ∧ LocallyProjective K cs.p ∧
      us ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = fs ∧
      vs ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = fs ∧
      IsPullback vX aus.j au.j vPu ∧
      IsPullback vPu aus.p au.p (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) φ.toRingHom))) ∧
      IsPullback vX avs.j av.j vPv ∧
      IsPullback vPv avs.p av.p (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) φ.toRingHom))) ∧
      IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) φ.toRingHom))) Cs.j C.j vPC ∧
      IsPullback vPC Cs.p C.p (Spec.map (CommRingCat.ofHom φ.toRingHom)) ∧
      IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) φ.toRingHom))) C's.j C'.j vPC' ∧
      IsPullback vPC' C's.p C'.p (Spec.map (CommRingCat.ofHom φ.toRingHom)) ∧
      IsPullback vX cs.j c.j vPc ∧ IsPullback vPc cs.p c.p (Spec.map (CommRingCat.ofHom φ.toRingHom)) := by sorry
