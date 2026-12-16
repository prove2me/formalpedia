-- Prove2me | Theorems.hex_c4.hex_6a.Thm_GlobalTheory_Mum_ClosureDescent_exists_map_desc
-- name    : GlobalTheory.Mum.ClosureDescent.exists_map_desc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:25:11.975287+00:00
-- url     : https://prove2.me/theorems/c46a4bd3-e17b-5606-ac95-a9e721a01b0d
-- title:
--   Closure Descent: exists map desc
-- statement:
--   The Closure Descent construction uses the exists map desc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniformisedTraitDescentFiniteExt.lean#L120-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniformisedTraitDescentFiniteExt.lean#L120-L137

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_d3.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniTrait
import Definitions.hex_01.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegenerationDataPullbackInjectiveLocalHom
import Definitions.hex_91.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSemiAbelianUniformisationOfFiniteExtTrans
import Definitions.hex_7e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullDegUniqueAndComp
import Definitions.hex_d9.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonPullbackFractionFieldFiniteLocalExt
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPrimitiveRootUnitOnIff
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleSymmetryHypothesisBaseChange
import Definitions.hex_60.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDescOfPoints
import Definitions.hex_8c.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaleCompletionOfDimOneNormal
import Definitions.hex_56.hex_06.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_Integral
import Definitions.hex_5f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisedTraitDescentFiniteExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.ClosureDescent
open GlobalTheory.ThetaDescent

theorem GlobalTheory.Mum.ClosureDescent.exists_map_desc {Ω : Type} [Field Ω] (M₀ : Subfield Ω) (P₁ P₂ : PolAV (Sp M₀)) (B : PolAV (Sp Ω))
    {b₁ : B.A.left ⟶ P₁.A.left} {b₂ : B.A.left ⟶ P₂.A.left} (h₁ : Fib B P₁ M₀.subtype b₁) (h₂ : Fib B P₂ M₀.subtype b₂) :
    ∃ s : Finset Ω, ∀ (M : Subfield Ω) (h : M₀ ≤ M), (s : Set Ω) ⊆ M → ∀ (Q₁ Q₂ : PolAV (Sp M))
      (q₁ : Q₁.A.left ⟶ P₁.A.left) (q₂ : Q₂.A.left ⟶ P₂.A.left) (c₁ : B.A.left ⟶ Q₁.A.left) (c₂ : B.A.left ⟶ Q₂.A.left),
      Fib Q₁ P₁ (Subfield.inclusion h) q₁ → Fib Q₂ P₂ (Subfield.inclusion h) q₂ → c₁ ≫ q₁ = b₁ → c₂ ≫ q₂ = b₂ →
      Fib B Q₁ M.subtype c₁ → Fib B Q₂ M.subtype c₂ → ∃ u : Q₁.A ⟶ Q₂.A, c₁ ≫ u.left = c₂ := by sorry
