-- Prove2me | Theorems.hex_a2.hex_4c.Thm_WeilConjectures_PoincareDuality_TraceFK_projectiveLineKummer_fibre
-- name    : WeilConjectures.PoincareDuality.TraceFK.projectiveLineKummer_fibre
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T19:11:58.824154+00:00
-- url     : https://prove2.me/theorems/a24c011b-d279-5b8d-8172-841a0ff2cbd8
-- title:
--   The Kummer class has degree one on fibres
-- statement:
--   Here `projectiveLineKummerMap` is the map $\mathbb Z/m\to R^2\pi_*\mu_m$ on $\mathbb P^1_A$ given by the Kummer class of $\mathcal O(1)$, for $m$ invertible and a primitive $m$-th root of unity $\zeta$ in $A$. For $\rho:A\to L$ with $m$ invertible in $L$, the restriction of the Kummer class to $\mathbb P^1_L$ has degree $1$ under $H^2(\mathbb P^1_L,\mu_m)\cong\mathbb Z/m$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_4b.hex_5a.Def_WeilConjectures_Etale_CartanHeavy1
import Definitions.hex_fd.hex_a2.Def_WeilConjectures_Etale_CartanHeavy2
import Definitions.hex_23.hex_af.Def_WeilConjectures_Etale_EtalePointDataHeavy
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
import Definitions.hex_99.hex_1c.Def_WeilConjectures_GaloisCohomology_AmitsurComplexHeavy
import Definitions.hex_15.hex_85.Def_WeilConjectures_GaloisCohomology_InflationHeavy
import Definitions.hex_d7.hex_5a.Def_WeilConjectures_HigherDirectImage_CurveFibrePicHeavy2
import Mathlib
import Definitions.hex_12.hex_e1.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineClass
import Definitions.hex_60.hex_aa.Def_WeilConjectures_TraceFormula_FinitenessDevissageP1

open WeilConjectures WeilConjectures.PoincareDuality WeilConjectures.P1Coherent WeilConjectures.HigherDirectImage
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine
open WeilConjectures.ProjLine
open WeilConjectures.P1Coherent.P1Open
open WeilConjectures.HigherDirectImage.Curve
variable {A : Type} [CommRing A] {L : Type} [Field L] [IsAlgClosed L]
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.projectiveLineKummer_fibre {ρ : A →+* L} {g : P1 L ⟶ P1 A}
    (hP : IsPullback g (P1.π L) (P1.π A) (Spec.map (CommRingCat.ofHom ρ)))
    (m : ℕ) [NeZero m] {ζ : A} (hζ : ζ ^ m = 1)
    (hu : ∀ k : ℕ, 0 < k → k < m → IsUnit (ζ ^ k - 1))
    (hm : IsUnit (m : Γ(P1 A, ⊤))) (hn : (m : L) ≠ 0) :
    let hζ' := isPrimitiveRoot_map m hζ hu ρ
    H2muEquivZMod (P1.π L) m hn
      ((Ext.mk₀ (freeSheafTerminalIso _ (termIsTerminal (P1 L))).inv).comp
        ((res g _ 2 (projectiveLineKummerClass A m hζ hu hm)).comp
          (Ext.mk₀ ((constIso g (ZN.{0} m)).hom ≫ phi (P1.π L) m hζ')) (add_zero 2))
        (zero_add 2)) = -1 := by sorry
