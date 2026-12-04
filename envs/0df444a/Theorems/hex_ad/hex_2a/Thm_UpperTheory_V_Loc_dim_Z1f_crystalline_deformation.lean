-- Prove2me | Theorems.hex_ad.hex_2a.Thm_UpperTheory_V_Loc_dim_Z1f_crystalline_deformation
-- name    : UpperTheory.V.Loc.dim_Z1f_crystalline_deformation
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:14:18.029385+00:00
-- url     : https://prove2.me/theorems/ad2aa637-3772-580e-b48d-4eb5be2dd0b0
-- title:
--   Loc: dim Z1f crystalline deformation
-- statement:
--   The Loc construction uses the dim Z1f crystalline deformation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/DimZ1fCrystallineDeformation.lean#L194-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/DimZ1fCrystallineDeformation.lean#L194-L268

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_33.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_KisinCrTrivial
import Definitions.hex_46.hex_1d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsNeOne
import Definitions.hex_d0.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsIntBasis
import Definitions.hex_d9.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsUniqueUnramifiedCocycleFrobeniusValue
import Definitions.hex_2b.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_Z1fMap
import Definitions.hex_39.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IqBasic
import Definitions.hex_fa.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PtCont
import Definitions.hex_80.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_AdRepBaseLiftApply
import Definitions.hex_38.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_DimZ1fCrystallineDeformation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.Published IsLocalRing Polynomial

theorem UpperTheory.V.Loc.dim_Z1f_crystalline_deformation :
    LocalPublishedTheorems → ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [IsAdicComplete (maximalIdeal O) O] (D : Dat3 l O) (E : Type) [Field E] [Algebra ℚ_[l] E] [Module.Finite ℚ_[l] E] [Algebra O E] [Algebra ℤ_[l] E] [IsScalarTower ℤ_[l] O E] [IsScalarTower ℤ_[l] ℚ_[l] E] [TopologicalSpace E] [IsModuleTopology ℚ_[l] E] [IsTopologicalRing E] (j : ℤ), Module.Finite E ↥(finiteCocycles (MonoidHom.id _) (adRep (D.rz E))) ∧ finrank E ↥(finiteCocycles (MonoidHom.id _) (adRep (D.rz E)) ⊓ Submodule.pi Set.univ fun _ => gw E j) = locDims j ∧ (∀ γ ∈ finiteCocycles (MonoidHom.id _) (adRep (D.rz E)), (fun g => Matrix.of fun a b => if wt a b = j then γ g a b else 0) ∈ finiteCocycles (MonoidHom.id _) (adRep (D.rz E))) ∧ ∀ γ ∈ Z1 (adRep (D.rz E)), (∀ g, γ g ∈ gw E j) → (j < 0 → (γ ∈ finiteCocycles (MonoidHom.id _) (adRep (D.rz E)) ↔ γ ∈ B1 (adRep (D.rz E)))) ∧ (j = 0 → (γ ∈ finiteCocycles (MonoidHom.id _) (adRep (D.rz E)) ↔ ∀ g ∈ Iq l, γ g = 0)) := by sorry
