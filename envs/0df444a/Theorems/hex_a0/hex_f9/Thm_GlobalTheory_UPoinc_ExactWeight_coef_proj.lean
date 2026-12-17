-- Prove2me | Theorems.hex_a0.hex_f9.Thm_GlobalTheory_UPoinc_ExactWeight_coef_proj
-- name    : GlobalTheory.UPoinc.ExactWeight.coef_proj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:10:48.221465+00:00
-- url     : https://prove2.me/theorems/a0f9373e-ee99-51f0-8a96-4f0a5d0f6807
-- title:
--   Exact Weight: coef proj
-- statement:
--   The Exact Weight construction uses the coef proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightPartAttainsBoundUniqueShortestVector.lean#L68-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightPartAttainsBoundUniqueShortestVector.lean#L68-L113

import Mathlib
import Definitions.hex_14.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGenLab
import Definitions.hex_ec.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeightSpaceValuesIntegralTorsionBoundShortestVec
import Definitions.hex_07.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormThetaConstantLePrimitiveGeneratorScale
import Definitions.hex_67.hex_62.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SectionValueAtTorsionPointEqSumTerms
import Definitions.hex_f2.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValueAtFormalTorsion
import Definitions.hex_52.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaConstantValuationsUnitsEveryCoset
import Definitions.hex_54.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UTorsClosed
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_4a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightPartAttainsBoundUniqueShortestVector
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc.USum GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.ExactWeight
open GlobalTheory.ZH.WeightBound GlobalTheory.ZH.GlobalGen GlobalTheory.TorusExt
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {p : ℕ} [Fact p.Prime]
  {y₀ : S.R →+* PadicAlgCl p} {u : ρ.UTest p y₀}
set_option maxHeartbeats 1000000

theorem GlobalTheory.UPoinc.ExactWeight.coef_proj (hLL : LL) (hU : UTorsSt) [ArithBase o Ω] [CharZero u.V] (l : u.Lab) (Φ : u.Geom)
    {w₀ : W0 u.U.toUnifPre} (hw₀ : w₀.IsGen) (α : u.D.toPre.X) (i : S.J) {t : SecA u.A (PadicAlgCl p) S.N}
    (ht : IsComb Φ.s (fun j => y₀ (algebraMap o S.R (S.proj _ (l.wt α) j i))) t)
    {σ σ₁ : Fam u.D.toPre (PadicAlgCl p) S.N} (hσ : u.U.ExpandsF (PadicAlgCl p) S.N w₀ t σ)
    (hσ₁ : u.U.ExpandsF (PadicAlgCl p) S.N w₀ (Φ.s i) σ₁) {g : GtPtF u.D.toPre (PadicAlgCl p)}
    {w : GlobalTheory.UT.Frm u.D.toPre (PadicAlgCl p) S.N g.b} (hw : w.IsGen) : coef σ g w α = coef σ₁ g w α := by sorry
