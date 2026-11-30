-- Prove2me | Theorems.hex_a6.hex_fe.Thm_P2M_GlobalTheory_GenericFibreExtend_isGen_of_equations__95bde6d1770b
-- name    : P2M_GlobalTheory_GenericFibreExtend_isGen_of_equations__95bde6d1770b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:43:32.865797+00:00
-- url     : https://prove2.me/theorems/a6fedfe9-ecdf-5dc0-acf9-01aee2ed2e7d
-- title:
--   P2 M Global Theory Generic Fibre Extend is Gen of equations  95bde6d1770b: P2 M Global Theory Generic Fibre Extend is Gen of equations  95bde6d1770b
-- statement:
--   The P2 M Global Theory Generic Fibre Extend is Gen of equations  95bde6d1770b construction uses the P2 M Global Theory Generic Fibre Extend is Gen of equations  95bde6d1770b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsRigidifiedExtensionOfGenericFibre.lean#L53-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsRigidifiedExtensionOfGenericFibre.lean#L53-L75

import Mathlib
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_13.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsLineBundleExtension
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfIsDiscreteValuationRing
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_c0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfSmooth
import Definitions.hex_9e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_UniqueFactorizationMonoidOfIsRegularRingOfIsLoca
import Definitions.hex_aa.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsPrincipalMapAwayOfHasProjectiveDimensionLE
import Definitions.hex_32.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsHasProjectiveDimensionLEOfResidueField
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_7d.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsRigidifiedExtensionOfGenericFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ExtendLineBundle
noncomputable section
open GlobalTheory GlobalTheory.GenericFibreExtend
variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]

theorem P2M_GlobalTheory_GenericFibreExtend_isGen_of_equations__95bde6d1770b (M N : LB Y) (a : M.ι → Y.functionFieldˣ) (b : N.ι → Y.functionFieldˣ)
    (ha : ∀ i k, genericPoint Y ∈ M.U i → genericPoint Y ∈ M.U k →
      unitVal _ (M.g i k) = a i / a k)
    (hb : ∀ i k, genericPoint Y ∈ N.U i → genericPoint Y ∈ N.U k →
      unitVal _ (N.g i k) = b i / b k)
    (s : ∀ p : M.ι × N.ι, Γ(Y, M.U p.1 ⊓ N.U p.2)ˣ)
    (hs : ∀ p, genericPoint Y ∈ (M.U p.1 ⊓ N.U p.2) → unitVal _ (s p) = a p.1 / b p.2) :
    LB.Gen.IsGen (⟨s⟩ : LB.Iso N M) := by sorry

alias «GlobalTheory».«GenericFibreExtend».«isGen_of_equations'» := P2M_GlobalTheory_GenericFibreExtend_isGen_of_equations__95bde6d1770b
