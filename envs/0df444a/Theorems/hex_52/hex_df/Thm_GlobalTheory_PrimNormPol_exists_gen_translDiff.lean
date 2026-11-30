-- Prove2me | Theorems.hex_52.hex_df.Thm_GlobalTheory_PrimNormPol_exists_gen_translDiff
-- name    : GlobalTheory.PrimNormPol.exists_gen_translDiff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:30:19.671554+00:00
-- url     : https://prove2.me/theorems/52dfd422-43e3-4c51-bb6b-bae5bfabe0b4
-- title:
--   Prim Norm Pol: exists gen transl Diff
-- statement:
--   The Prim Norm Pol construction uses the exists gen transl Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/NormalisedPolarisation.lean#L119-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/NormalisedPolarisation.lean#L119-L133

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_ee.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NormalisedPolarisation
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull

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
open GlobalTheory GlobalTheory.PrimNormPol
open GlobalTheory.MulPull GlobalTheory.PrimNorm
variable {S : Scheme.{0}} {B : Over S} [GrpObj B] [IsCommMonObj B] {L : LB B.left}
omit [IsCommMonObj B]

theorem GlobalTheory.PrimNormPol.exists_gen_translDiff (hL : L.IsLB) {T : Over S} (x : T ⟶ B) (W : (T ⊗ B).left.Opens)
    (h : ∀ (Z : Over S) (ρ : Z ⟶ T ⊗ B), (∀ z, ρ.left z ∈ W) →
      cls L (((ρ ≫ fst T B) ≫ x) * (ρ ≫ snd T B)).left ^ (1 : ℤ) * cls L (ρ ≫ snd T B).left ^ (-1 : ℤ) = 1) :
    ∃ c : LB.Gen ((Out.translDiff B L x).pull W.ι), c.IsGen := by sorry
