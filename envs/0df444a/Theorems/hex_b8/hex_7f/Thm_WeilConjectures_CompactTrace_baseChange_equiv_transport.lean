-- Prove2me | Theorems.hex_b8.hex_7f.Thm_WeilConjectures_CompactTrace_baseChange_equiv_transport
-- name    : WeilConjectures.CompactTrace.baseChange_equiv_transport
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T00:38:02.108694+00:00
-- url     : https://prove2.me/theorems/b87f1050-ad2d-5e2c-804d-a4364feb3529
-- title:
--   Transport of a characterized base change isomorphism along isomorphisms of coefficients
-- statement:
--   Let $f:P\to S$, $s:\operatorname{Spec}\Omega\to S$ a geometric point ($\Omega$ separably closed), $P_s=P\times_S\operatorname{Spec}\Omega$, $q\in\mathbb N$, and $\psi:F\cong F'$ an isomorphism of abelian sheaves on $P$. Suppose given $\iota':F'|_{P_s}\cong G'$ and an isomorphism $e':(R^qf_*F')_s\cong H^q(P_s,G')$ characterized by the fact that $H^q(\iota'^{-1})\circ e'$ followed by the comparison $H^q(P_s,-)\to(R^q(\mathrm{pr})_*-)_s$ is the base change map. Then for every $\iota:F|_{P_s}\cong G$ there is an isomorphism $e:(R^qf_*F)_s\cong H^q(P_s,G)$ with the same characterization.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Theorem 8.7 (1), p. 91 (PDF p. 107). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a1.hex_23.Def_WeilConjectures_CompactTrace_CompactTraceGeometricFiberComparison

set_option autoImplicit false
open WeilConjectures
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.CompactTrace.baseChange_equiv_transport {P S : Scheme.{0}} (f : P ⟶ S)
    {Omega : Type} [Field Omega] [IsSepClosed Omega] (s : Spec (.of Omega) ⟶ S) (q : ℕ)
    {F F' : SmallEtaleAbelianSheaf P} (ψ : F ≅ F') {G G' : SmallEtaleAbelianSheaf (pullback f s)}
    (ι' : (smallEtalePullback (pullback.fst f s)).obj F' ≅ G')
    (e' : ToType ((Scheme.pointSmallEtale s).sheafFiber.obj ((higherDirectImage f q).obj F')) ≃+
      SmallEtaleCohomology (pullback f s) G' q)
    (h' : ∀ y, WeilConjectures.CompactTrace.cohomologyToStalk (pullback.snd f s) q _
      (Sheaf.H.map ι'.inv q (e' y)) = WeilConjectures.CompactTrace.stalkBaseChange f s q F' y)
    (ι : (smallEtalePullback (pullback.fst f s)).obj F ≅ G) :
    ∃ e : ToType ((Scheme.pointSmallEtale s).sheafFiber.obj ((higherDirectImage f q).obj F)) ≃+
        SmallEtaleCohomology (pullback f s) G q,
      ∀ y, WeilConjectures.CompactTrace.cohomologyToStalk (pullback.snd f s) q _
        (Sheaf.H.map ι.inv q (e y)) = WeilConjectures.CompactTrace.stalkBaseChange f s q F y := by sorry
