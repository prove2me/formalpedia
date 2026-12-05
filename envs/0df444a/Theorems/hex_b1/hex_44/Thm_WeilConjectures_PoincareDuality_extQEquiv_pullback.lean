-- Prove2me | Theorems.hex_b1.hex_44.Thm_WeilConjectures_PoincareDuality_extQEquiv_pullback
-- name    : WeilConjectures.PoincareDuality.extQEquiv_pullback
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T13:15:08.774988+00:00
-- url     : https://prove2.me/theorems/b144fce1-5bac-5285-a401-99e06004c202
-- title:
--   Pullback compatibility of the identification of Ext into Q_l/Z_l with cohomology
-- statement:
--   Let $\ell$ be a prime, $X$ a scheme, $Q=\mathbb Q_\ell/\mathbb Z_\ell$ and $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$, and let $e_\nu:\operatorname{Ext}^s_X(\Lambda_{\nu,X},Q_X)\cong H^s(X,\Lambda_\nu)$ be the identification `extQEquiv`. For every endomorphism $g:X\to X$ and every $y\in\operatorname{Ext}^s_X(\Lambda_{\nu,X},Q_X)$ one has $e_\nu(g^*y)=g^*(e_\nu(y))$, where $g^*$ on Ext is pullback followed by the identifications $g^*\Lambda_X\cong\Lambda_X$, $g^*Q_X\cong Q_X$.
-- source:
--   A. Grothendieck, Sur quelques points d'algèbre homologique (Tôhoku Math. J. 9, 1957), 2.2.1; J. S. Milne, Lectures on Étale Cohomology (v2.21, 2013), 14.20; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 3.2.6. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_df.hex_14.Def_WeilConjectures_Etale_ExtTorsDuality
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_89.hex_51.Def_WeilConjectures_Etale_TorsionInjectiveAcyclic
import Definitions.hex_a8.hex_19.Def_WeilConjectures_PoincareDuality_CurveTraceExtDual
import Definitions.hex_68.hex_11.Def_WeilConjectures_PoincareDuality_CurveTraceExtDualAux
import Definitions.hex_d3.hex_1d.Def_WeilConjectures_PoincareDuality_CurveTracePairing
import Definitions.hex_3b.hex_cb.Def_WeilConjectures_TraceFormula_LevelExactSequence

set_option autoImplicit false
open WeilConjectures
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ExtTors WeilConjectures.PoincareDuality.ExtQ
open WeilConjectures.TraceFormula.Assembly (iotaLam)

theorem WeilConjectures.PoincareDuality.extQEquiv_pullback (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{0}) (g : X ⟶ X) (ν s : ℕ) (y : Ext (const X (Lam.{0} ℓ ν)) (qSh ℓ X) s) :
    extQEquiv ℓ X ν s (pullbackExt g (Lam.{0} ℓ ν) (qAb ℓ) s y) =
      pullbackFin ℓ g ν s (extQEquiv ℓ X ν s y) := by sorry
