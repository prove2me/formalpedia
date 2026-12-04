-- Prove2me | Theorems.hex_9d.hex_13.Thm_GlobalTheory_OddLinearisation_sq_lift_mul
-- name    : GlobalTheory.OddLinearisation.sq_lift_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:45:54.992155+00:00
-- url     : https://prove2.me/theorems/9d130352-7c9b-5267-a25e-0fb0656103e8
-- title:
--   Odd Linearisation: sq lift mul
-- statement:
--   The Odd Linearisation construction uses the sq lift mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SymAndLinearisationOdd.lean#L24-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SymAndLinearisationOdd.lean#L24-L57

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SymmetricLiftOddOrderExistsUnique
import Definitions.hex_bd.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbPowDescendsOfIsotropic
import Definitions.hex_30.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SeesawRigidifiedLineBundleDenseFibresStatement
import Definitions.hex_c1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymAndLinearisationOdd
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.OddLinearisation
open KerPow ThetaSplit

theorem GlobalTheory.OddLinearisation.sq_lift_mul {G U : Type} [CommGroup G] [CommGroup U] (f f' F n : G → U) (D D' : G) (a c c' : U)
    (hF : ∀ g, F g = f g * f' (D * g) * a)
    (hc : ∀ g, f g * (f (D * g)⁻¹ * n (D * g) * (n g)⁻¹) = c)
    (hc' : ∀ g, f' g * (f' (D' * g)⁻¹ * n (D' * g) * (n g)⁻¹) = c')
    (comm : ∀ g, f g * f' (D * g) = f' g * f (D' * g)) (g : G) :
    F g * (F (D * D' * (D * D' * g))⁻¹ * n (D * D' * (D * D' * g)) * (n (D * D' * g))⁻¹)⁻¹ =
      f g * (f (D * (D * g))⁻¹ * n (D * (D * g)) * (n (D * g))⁻¹)⁻¹ *
      (f' (D * D * g) * (f' (D' * (D' * (D * D * g)))⁻¹ * n (D' * (D' * (D * D * g))) *
        (n (D' * (D * D * g)))⁻¹)⁻¹) := by sorry
