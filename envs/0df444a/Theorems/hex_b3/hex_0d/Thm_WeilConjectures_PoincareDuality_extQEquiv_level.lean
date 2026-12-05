-- Prove2me | Theorems.hex_b3.hex_0d.Thm_WeilConjectures_PoincareDuality_extQEquiv_level
-- name    : WeilConjectures.PoincareDuality.extQEquiv_level
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T13:15:10.11176+00:00
-- url     : https://prove2.me/theorems/b30df314-0c40-5bfa-b338-a1b95549785a
-- title:
--   Level compatibility of the identification of Ext into Q_l/Z_l with cohomology
-- statement:
--   Let $\ell$ be a prime, $X$ a scheme, $Q=\mathbb Q_\ell/\mathbb Z_\ell$ and $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$, with constant sheaves $Q_X$ and $\Lambda_{\nu,X}$ on the small étale site. Let $e_\nu:\operatorname{Ext}^s_X(\Lambda_{\nu,X},Q_X)\cong H^s(X,\Lambda_\nu)$ be the identification `extQEquiv` (through $\Lambda_{\nu,X}\cong Q_X[\ell^{\nu+1}]$). For $y\in\operatorname{Ext}^s_X(\Lambda_{\nu+1,X},Q_X)$ one has $e_\nu(y\circ\iota)=\operatorname{red}(e_{\nu+1}(y))$, where $\iota:\Lambda_\nu\to\Lambda_{\nu+1}$ is multiplication by $\ell$ and $\operatorname{red}:H^s(X,\Lambda_{\nu+1})\to H^s(X,\Lambda_\nu)$ is reduction.
-- source:
--   J. S. Milne, Lectures on Étale Cohomology (v2.21, 2013), 14.20; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 3.2.6. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_df.hex_14.Def_WeilConjectures_Etale_ExtTorsDuality
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_89.hex_51.Def_WeilConjectures_Etale_TorsionInjectiveAcyclic
import Definitions.hex_a8.hex_19.Def_WeilConjectures_PoincareDuality_CurveTraceExtDual
import Definitions.hex_68.hex_11.Def_WeilConjectures_PoincareDuality_CurveTraceExtDualAux
import Definitions.hex_d3.hex_1d.Def_WeilConjectures_PoincareDuality_CurveTracePairing
import Definitions.hex_82.hex_8d.Def_WeilConjectures_PoincareDuality_PadicPairing
import Definitions.hex_3b.hex_cb.Def_WeilConjectures_TraceFormula_LevelExactSequence
import Definitions.hex_14.hex_04.Def_WeilConjectures_TraceFormula_LevelSystem

set_option autoImplicit false
open WeilConjectures
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ExtTors WeilConjectures.PoincareDuality.ExtQ
open WeilConjectures.TraceFormula.Assembly (iotaLam)

theorem WeilConjectures.PoincareDuality.extQEquiv_level (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{0}) (ν s : ℕ) (y : Ext (const X (Lam.{0} ℓ (ν + 1))) (qSh ℓ X) s) :
    extQEquiv ℓ X ν s ((Ext.mk₀ ((constantSheaf (smallEtaleSiteTopology X) Ab.{1}).map
      (iotaLam.{0} ℓ ν))).comp y (zero_add s)) = redH ℓ X ν s (extQEquiv ℓ X (ν + 1) s y) := by sorry
