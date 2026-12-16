-- Prove2me | Theorems.hex_73.hex_b2.Thm_GlobalTheory_Mum_DataDescent_nonempty_isPullDeg
-- name    : GlobalTheory.Mum.DataDescent.nonempty_isPullDeg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:36:59.23364+00:00
-- url     : https://prove2.me/theorems/73b26101-7b9f-5dca-bd53-27e908533dd2
-- title:
--   Data Descent: nonempty is Pull Deg
-- statement:
--   The Data Descent construction uses the nonempty is Pull Deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyDegDataIsoOfGaloisDescendedGroup.lean#L191-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyDegDataIsoOfGaloisDescendedGroup.lean#L191-L301

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisInvariantFunctionsFlatBaseChange
import Definitions.hex_b6.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisDescentInvariantMorphismFlatExistsUniqueStatement
import Definitions.hex_15.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackUniformisationOfLineBundleIsoStatement
import Definitions.hex_ed.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationDegenerationDataUnique
import Definitions.hex_5f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsIsoOfIsClosedImmersionOfThickeningsOfIsProper
import Definitions.hex_d6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullFOfGenRel
import Definitions.hex_46.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsPullDegOfVal
import Definitions.hex_3f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolarisedAVIsoDescendsOfRationalThreeTorsion
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_f2.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyDegDataIsoOfGaloisDescendedGroup
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act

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
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.DataDescent
open GlobalTheory.ArcPull
open GlobalTheory.PsiEvenPull (proj)
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] [IsLocalRing R'] {ρ : R →+* R'}

theorem GlobalTheory.Mum.DataDescent.nonempty_isPullDeg (hρ : FinExt ρ) (hG : IsGal ρ) {D D₁ : DegPre R} (hB : D₁.TauBimult) {D' : DegPre R'}
    (hD : IsPullDeg ρ D D') (h₁ : IsPullDeg ρ D₁ D') (act : Gal ρ → (D'.P.A.left ⟶ D'.P.A.left))
    (a₀ : ∀ σ, act σ ≫ D'.P.A.hom = D'.P.A.hom ≫ spMap (Gal.hom σ)) (a : ∀ σ, act σ ≫ proj hD = proj hD)
    (a₁ : ∀ σ, act σ ≫ proj h₁ = proj h₁) : Nonempty (IsPullDeg (RingHom.id R) D₁ D) := by sorry
