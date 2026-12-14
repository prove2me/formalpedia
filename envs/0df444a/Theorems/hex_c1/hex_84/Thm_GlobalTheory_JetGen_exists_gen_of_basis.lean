-- Prove2me | Theorems.hex_c1.hex_84.Thm_GlobalTheory_JetGen_exists_gen_of_basis
-- name    : GlobalTheory.JetGen.exists_gen_of_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:17:52.938615+00:00
-- url     : https://prove2.me/theorems/c18400a8-acdb-5228-9cba-5069b5139822
-- title:
--   Jet Gen: exists gen of basis
-- statement:
--   The Jet Gen construction uses the exists gen of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetMorphismDeterminantGenerator.lean#L21-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetMorphismDeterminantGenerator.lean#L21-L41

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetMorphismDeterminantGenerator
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.LatVal GlobalTheory.LatJet
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.JetGen
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]

theorem GlobalTheory.JetGen.exists_gen_of_basis {L L' : Type*} [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module B L'] {g : ℕ}
    (e : Module.Basis (Fin g) R L) (e' : Module.Basis (Fin g) B L') (φ : L →ₛₗ[algebraMap R B] L') (hφ : ∀ j, φ (e j) = e' j)
    (δ : L [⋀^Fin g]→ₗ[R] R) (hδ : Submodule.span R {δ} = ⊤) :
    ∃ δ' : L' [⋀^Fin g]→ₗ[B] B, Submodule.span B {δ'} = ⊤ ∧ ∀ v, δ' (fun j ↦ φ (v j)) = algebraMap R B (δ v) := by sorry
