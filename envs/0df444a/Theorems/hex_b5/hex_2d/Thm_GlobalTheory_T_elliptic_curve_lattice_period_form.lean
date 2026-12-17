-- Prove2me | Theorems.hex_b5.hex_2d.Thm_GlobalTheory_T_elliptic_curve_lattice_period_form
-- name    : GlobalTheory.T.elliptic_curve_lattice_period_form
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:56:52.80955+00:00
-- url     : https://prove2.me/theorems/b52d45d3-8762-5468-bb76-42665620fad5
-- title:
--   T: elliptic curve lattice period form
-- statement:
--   The T construction uses the elliptic curve lattice period form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EllipticCurveLatticePeriodFormStatement.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EllipticCurveLatticePeriodFormStatement.lean#L12-L16

import Mathlib
import Definitions.hex_ad.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticCurveLatticePeriodForm
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_d0.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticCurveLatticePeriodFormStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatVal GlobalTheory.LatJet
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.elliptic_curve_lattice_period_form : ∀ (d : ℕ) (τ : ℂ), 0 < d → τ ^ 2 = -(d : ℂ) →
  ∃ (A₀ : Over (Sp Qb)) (_ : GrpObj A₀) (A : Over (Sp ℂ)) (_ : GrpObj A) (p : A.left ⟶ A₀.left) (L : LB A.left)
    (u : HolUnif A L 1) (c : ℂ), IsAbelianScheme A₀ ∧ SmoothOfRelativeDimension 1 A₀.hom ∧
    IsGrpPullback A A₀ (spMap (algebraMap Qb ℂ)) p ∧ L.IsLB ∧ c ≠ 0 ∧ ∀ z ∈ u.Λ, ∃ a b : ℤ, z 0 = c * (a + b * τ) := by sorry
