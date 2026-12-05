-- Prove2me | Theorems.hex_ab.hex_a6.Thm_WeilConjectures_PoincareDuality_TraceFK_projectiveFibreDegree_class
-- name    : WeilConjectures.PoincareDuality.TraceFK.projectiveFibreDegree_class
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:10:39.410795+00:00
-- url     : https://prove2.me/theorems/aba62fdc-ed1f-5ddb-bd14-8e826c00c2fd
-- title:
--   The degree of a fibre class is the Kummer degree
-- statement:
--   Let $\rho:A\to\Omega$ with $\Omega$ algebraically closed, $v:\mathbb P^1_\Omega\to\mathbb P^1_A$, $m>0$ invertible in $\Omega$ and $\zeta\in A$ a primitive $m$-th root of unity. For $t\in H^2(\mathbb P^1_\Omega,\mathbb Z/m)$, the fibre degree of the fibre class of $t$ is the degree in $H^2(\mathbb P^1_\Omega,\mu_m)\cong\mathbb Z/m$ of the image of $t$ under $\mathbb Z/m\cong\mu_m$ defined by the image of $\zeta$.
-- source:
--   Auxiliary step, of this formalization, in the proof of “The chart trace on a fibre class is the curve trace of the restricted class”, which follows E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, Lemma 1.9 and the trace $S_{X/S}=S_{\mathbb A^d_S/S}\circ S_{X/\mathbb A^d_S}$ attached to an étale chart, pp. 140–141 (PDF pp. 156–157). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity without henselizations: the image of $H^0$ of geometric fibres, its dual in $H^2_c$, and the trace, pp. 147–148 (PDF pp. 163–164). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Theorem 8.7 (1), p. 91 (PDF p. 107). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_4b.hex_5a.Def_WeilConjectures_Etale_CartanHeavy1
import Definitions.hex_fd.hex_a2.Def_WeilConjectures_Etale_CartanHeavy2
import Definitions.hex_23.hex_af.Def_WeilConjectures_Etale_EtalePointDataHeavy
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
import Definitions.hex_99.hex_1c.Def_WeilConjectures_GaloisCohomology_AmitsurComplexHeavy
import Definitions.hex_15.hex_85.Def_WeilConjectures_GaloisCohomology_InflationHeavy
import Definitions.hex_43.hex_47.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineFibreClassTraceHeavy
import Mathlib
import Definitions.hex_62.hex_22.Def_WeilConjectures_PoincareDuality_TraceFKRelativeCurveTransferClass

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.ProjLine WeilConjectures.HigherDirectImage.Curve
variable {A Ω : Type} [CommRing A] [Field Ω] [IsAlgClosed Ω]
  (ρ : A →+* Ω) (v : P1 Ω ⟶ P1 A) (m : ℕ) [NeZero m]
  {ζ : A} (hζ : ζ ^ m = 1)
  (hu : ∀ k : ℕ, 0 < k → k < m → IsUnit (ζ ^ k - 1))
  (hmΩ : (m : Ω) ≠ 0)
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.projectiveFibreDegree_class (t : (constZN (P1 Ω) m).H 2) :
    projectiveLineFibreDegree ρ v m hζ hu hmΩ (projectiveFibreClass v m t) =
      H2muEquivZMod (P1.π Ω) m hmΩ
        (Sheaf.H.map (phi (P1.π Ω) m (isPrimitiveRoot_map m hζ hu ρ)) 2 t) := by sorry
