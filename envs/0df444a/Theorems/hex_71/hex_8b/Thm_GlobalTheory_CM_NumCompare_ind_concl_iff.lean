-- Prove2me | Theorems.hex_71.hex_8b.Thm_GlobalTheory_CM_NumCompare_ind_concl_iff
-- name    : GlobalTheory.CM.NumCompare.ind_concl_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:10:55.773152+00:00
-- url     : https://prove2.me/theorems/718bcd21-3f06-5bee-bdec-05a95783d73f
-- title:
--   Num Compare: ind concl iff
-- statement:
--   The Num Compare construction uses the ind concl iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/EqOfLeOfISupIndep.lean#L84-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/EqOfLeOfISupIndep.lean#L84-L143

import Mathlib
import Definitions.hex_fb.hex_eb.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ConclusionsAtIdentity
import Definitions.hex_9e.hex_e7.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DegreeIdentityCharacter
import Definitions.hex_4a.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKroneckerCharIff
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_d0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CubeLBPairingIsoIffWeilPairingCompatibleOverRing
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPullback
import Definitions.hex_02.hex_81.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HasTypeBaseChange
import Definitions.hex_cf.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieAlgebraEigenDecompositionCMSignature
import Definitions.hex_a7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_DegreeLieLatticesCmTripleBaseChange
import Definitions.hex_91.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueExtendRingOfIntegersHom
import Definitions.hex_97.hex_85.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_BarEqOfLamEqMultiplier
import Definitions.hex_3b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOfLeOfISupIndep
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.NumCompare
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DegreeIdentityCharacter
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {K : Type} [Field K] [NumberField K]
variable {ρ : 𝓞 K} {σ₁ : K →+* ℂ} {p q : ℕ}

theorem GlobalTheory.CM.NumCompare.ind_concl_iff (X : CMObj H K ρ σ₁ p q) (FA : ∀ b, GenFib (X.A b).pol) (FB : GenFib X.B.pol)
    (M : ∀ j : Fin p ⊕ Fin q, (Fin (FA j.isLeft).P₀.g → K) →ₗ[K] (Fin FB.P₀.g → K)) :
    (let N : (Fin p ⊕ Fin q) × (𝓞 E →+* 𝓞 K) → Submodule (𝓞 K) (Fin FB.P₀.g → K) := fun x =>
      ((FA x.1.isLeft).eigLat (X.A x.1.isLeft).t.act x.2).map ((M x.1).restrictScalars (𝓞 K))
    (∀ x, N x ≤ FB.eigLat X.B.t.act x.2) ∧
    (∀ x, latRank K (N x) = open Classical in if x.2 H.rt = (if x.1.isLeft then ρ else -ρ) then 1 else 0) ∧
    (∀ j, Function.Injective (M j)) ∧
    iSupIndep (fun x => Submodule.span K (N x : Set (Fin FB.P₀.g → K))) ∧
    ⨆ x, Submodule.span K (N x : Set (Fin FB.P₀.g → K)) = ⊤) ↔
    ∀ τ : 𝓞 E →+* 𝓞 K,
      (∀ j : Fin p ⊕ Fin q, ∀ c ∈ (FA j.isLeft).eigLat (X.A j.isLeft).t.act τ, M j c ∈ FB.eigLat X.B.t.act τ) ∧
      (FB.eigLat X.B.t.act τ : Set (Fin FB.P₀.g → K)) ⊆
        Submodule.span K {y | ∃ j : Fin p ⊕ Fin q, ∃ c ∈ (FA j.isLeft).eigLat (X.A j.isLeft).t.act τ, y = M j c} := by sorry
