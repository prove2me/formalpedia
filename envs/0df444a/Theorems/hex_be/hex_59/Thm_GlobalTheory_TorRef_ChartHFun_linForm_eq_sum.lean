-- Prove2me | Theorems.hex_be.hex_59.Thm_GlobalTheory_TorRef_ChartHFun_linForm_eq_sum
-- name    : GlobalTheory.TorRef.ChartHFun.linForm_eq_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:47:17.991744+00:00
-- url     : https://prove2.me/theorems/be59a2fe-cbcc-51d8-9360-2d71bbe531c2
-- title:
--   Chart HFun: lin Form eq sum
-- statement:
--   The Chart HFun construction uses the lin Form eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConeLinearFormPositivity.lean#L22-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConeLinearFormPositivity.lean#L22-L30

import Mathlib
import Definitions.hex_a4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrdOfTraitOrdPt
import Definitions.hex_d7.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelFormAlongDvr
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_1c.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCdvrMkLeContinuum
import Definitions.hex_12.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_RegKrull
import Definitions.hex_87.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalizationAtPrimeIsDiscreteValuationRingOfHeig
import Definitions.hex_45.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeLinearFormPositivity
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
open GlobalTheory GlobalTheory.TorRef GlobalTheory.TorRef.ChartHFun
variable {X : Type} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

theorem GlobalTheory.TorRef.ChartHFun.linForm_eq_sum {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ X)
    (ℓ : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ) (be : LinearMap.BilinForm ℤ X) :
    ℓ be = ∑ i, ∑ j, ℓ (elemForm b i j) * be (b i) (b j) := by sorry
