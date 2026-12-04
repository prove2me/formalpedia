-- Prove2me | Theorems.hex_c4.hex_91.Thm_GlobalTheory_AmpModel_rel_of_genVal
-- name    : GlobalTheory.AmpModel.rel_of_genVal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:43:45.93057+00:00
-- url     : https://prove2.me/theorems/c491ad29-34b8-5fc0-9008-d582b082435e
-- title:
--   Amp Model: rel of gen Val
-- statement:
--   The Amp Model construction uses the rel of gen Val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EqOfValFGeneric.lean#L304-L377
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EqOfValFGeneric.lean#L304-L377

import Mathlib
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_0c.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LinearIndependentOfDetMemNonZeroDivisors
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_7e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardZerosOnTorsionLeOfSymmetricVeryAmple
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_b2.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOfValFGeneric
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.AmpModel
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
variable {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω} {U₀ : M.Z.Opens} {EE : M.Lat S.J} (Z : ZHOut ρ M U₀ EE)

theorem GlobalTheory.AmpModel.rel_of_genVal (hU₀ : (U₀ : Set M.Z).Nonempty) (k : ℤ) {I : Type} [Fintype I]
    (t : I → LB.Sec (LPow ρ.P.A ρ.P.L k (baseOver (Sp S.R)))) {W W₁ W₂ : M.Z.Opens} (h₁ : W ≤ W₁) (h₂ : W ≤ W₂)
    {n : ℕ} {c : I → Ω} {d : Fin n → I → Ω} {σ} {τ : Fin n → _}
    (hσ : GenVal ρ M U₀ Z.u₀ Z.G Z.φ Z.L.L Z.w k t c (Z.G.hom ⁻¹ᵁ W₁) σ)
    (hτ : ∀ i, GenVal ρ M U₀ Z.u₀ Z.G Z.φ Z.L.L Z.w k t (d i) (Z.G.hom ⁻¹ᵁ W₂) (τ i))
    (m : Fin n → Γ(M.Z, W)) (hm : ∀ l, c l = ∑ i, valF M.pt W (m i) * d i l)
    (Y : Scheme.{0}) (r : Y ⟶ Z.G.left) (y : Y) (j) (hy : Z.G.hom (r y) ∈ W)
    (hj : r y ∈ (powAlong Z.L.L k (𝟙 _)).U j) :
    gs r y _ (σ j) = ∑ i, gs (r ≫ Z.G.hom) y W (m i) * gs r y _ (τ i j) := by sorry
