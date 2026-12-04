-- Prove2me | Theorems.hex_c3.hex_f5.Thm_GlobalTheory_AbLaw_ExtProd_exists_tensor_addEquiv
-- name    : GlobalTheory.AbLaw.ExtProd.exists_tensor_addEquiv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:43:19.483574+00:00
-- url     : https://prove2.me/theorems/c3f552c0-fbb0-51d3-bfbb-628f1763a415
-- title:
--   Ext Prod: exists tensor add Equiv
-- statement:
--   The Ext Prod construction uses the exists tensor add Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ExistsSecOnRTensorEquiv.lean#L14-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ExistsSecOnRTensorEquiv.lean#L14-L45

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_01.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSecOnRTensorEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
noncomputable section
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.AbLaw.ExtProd

theorem GlobalTheory.AbLaw.ExtProd.exists_tensor_addEquiv {R A B C P Q N N' : Type*} [CommRing R] [CommRing A] [CommRing B]
    [CommRing C] [Algebra R A] [Algebra R B] [Algebra R C] [Algebra A C] [Algebra B C]
    [IsScalarTower R A C] [IsScalarTower R B C] [Algebra.IsPushout R B A C]
    [AddCommGroup P] [Module R P] [Module A P] [IsScalarTower R A P]
    [AddCommGroup Q] [Module R Q] [Module B Q] [IsScalarTower R B Q]
    [AddCommGroup N] [Module A N] [Module C N] [IsScalarTower A C N]
    [AddCommGroup N'] [Module B N'] [Module C N'] [IsScalarTower B C N']
    {j : P →ₗ[A] N} {j' : Q →ₗ[B] N'} (hj : IsBaseChange C j) (hj' : IsBaseChange C j') :
    ∃ E : P ⊗[R] Q ≃+ N ⊗[C] N', (∀ x y, E (x ⊗ₜ y) = j x ⊗ₜ j' y) ∧
      ∀ (r : R) z, E (r • z) = algebraMap R C r • E z := by sorry
