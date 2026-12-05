-- Prove2me | Theorems.hex_5a.hex_43.Thm_WeilConjectures_TraceFormula_Finiteness_exists_closed_finiteEtale_lcc_off
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_closed_finiteEtale_lcc_off
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T04:45:37.046864+00:00
-- url     : https://prove2.me/theorems/5a43f669-6b65-5f3e-9d2a-f698a3e87a9b
-- title:
--   A finite étale divisor off which a sheaf is locally constant
-- statement:
--   Let $\varphi:A\to B$, $m:\mathbb P^1_B\to\mathbb P^1_A$ compatible with $\varphi$ on the affine charts, $F$ on $\mathbb P^1_A$ finite locally constant over $D(f_0)$ of the affine chart, and $g\in B[X]$ monic separable with a power in $(\varphi(f_0))$. Then there is a closed $Z\subset\mathbb P^1_B$, finite étale over $B$, off which $m^*F$ is finite locally constant.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_7f.hex_82.Def_WeilConjectures_ProjectiveLine

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Polynomial
open WeilConjectures.ProjLine WeilConjectures.Etale
open CommRingCat (ofHom)
universe u
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] ULift.algebra'
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.TraceFormula.Finiteness.exists_closed_finiteEtale_lcc_off {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (m : P1 B ⟶ P1 A)
    (hm : P1.ιU B ≫ m = Spec.map (ofHom (Polynomial.mapRingHom φ)) ≫ P1.ιU A)
    {F : SmallEtaleAbelianSheaf (P1 A)} {f₀ : A[X]}
    (hF : IsFiniteLocallyConstant ((smallEtalePullback
      (Spec.map (ofHom (algebraMap A[X] (Localization.Away f₀))) ≫ P1.ιU A)).obj F))
    {g : B[X]} (hg : g.Monic) (hsep : IsCoprime g (derivative g)) {N : ℕ}
    (hN : g ^ N ∈ Ideal.span {f₀.map φ}) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ P1 B) (_ : IsClosedImmersion i),
      IsFinite (i ≫ P1.π B) ∧ Etale (i ≫ P1.π B) ∧
      IsFiniteLocallyConstant ((smallEtalePullback (jCompl i)).obj ((smallEtalePullback m).obj F)) := by sorry
