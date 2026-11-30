-- Prove2me | Theorems.hex_83.hex_ef.Thm_GlobalTheory_RecDict_coset_fin
-- name    : GlobalTheory.RecDict.coset_fin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:39:30.099557+00:00
-- url     : https://prove2.me/theorems/83ef2120-b87b-5b3e-91af-e1adf0454f58
-- title:
--   Rec Dict: coset fin
-- statement:
--   The Rec Dict construction uses the coset fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/FrameUniformEmbeddingThird.lean#L220-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/FrameUniformEmbeddingThird.lean#L220-L237

import Mathlib
import Definitions.hex_7e.hex_50.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_MarkSpec
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_Hat1
import Definitions.hex_2d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ConjEquivApply
import Definitions.hex_4c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslate
import Definitions.hex_6c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ComponentAttainedAtBaseFrame
import Definitions.hex_72.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryExistsWithPrescribedPartsStatement
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_60.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ComponentWModel
import Definitions.hex_2a.hex_85.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormLaws
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
import Definitions.hex_5c.hex_72.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatProofs
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_53.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Landherr__ExistsNormTensor_9eff20d6b37353d0
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameUniformEmbeddingThird
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi
open scoped TensorProduct Topology
open GlobalTheory.RecDict
open GlobalTheory GlobalTheory.RecDict
open scoped Matrix nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.RecDict.coset_fin {R : Type} [CommRing R] {n : ℕ} (S T : AddSubgroup (Fin n → R)) (g₁ g₂ δ : GL (Fin n) R) (N : ℕ)
    (h1 : ∀ w ∈ T, ∃ z ∈ S, g₁.1 *ᵥ z = w) (hδ : ∀ w ∈ T, δ.1 *ᵥ w ∈ T) (hδ' : ∀ w ∈ T, (δ⁻¹).1 *ᵥ w ∈ T)
    (u v w₁ w₂ b : Fin n → R) (hw₁ : w₁ ∈ T) (hw₂ : w₂ ∈ T) (hb : b ∈ T)
    (e₁ : u - g₁.1 *ᵥ v = N • w₁) (e₂ : u - g₂.1 *ᵥ v = N • w₂) (e₃ : δ.1 *ᵥ u = u + N • b) :
    ∃ y ∈ S, ((δ * g₁)⁻¹ * g₂).1 *ᵥ v - v = N • y := by sorry
