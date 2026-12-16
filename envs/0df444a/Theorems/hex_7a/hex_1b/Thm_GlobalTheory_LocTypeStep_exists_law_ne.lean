-- Prove2me | Theorems.hex_7a.hex_1b.Thm_GlobalTheory_LocTypeStep_exists_law_ne
-- name    : GlobalTheory.LocTypeStep.exists_law_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:43:00.662486+00:00
-- url     : https://prove2.me/theorems/7a1bc062-354b-57d1-af40-51bfa04363e3
-- title:
--   Loc Type Step: exists law ne
-- statement:
--   The Loc Type Step construction uses the exists law ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeHyperbolicPlaneResidue.lean#L124-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeHyperbolicPlaneResidue.lean#L124-L141

import Mathlib
import Definitions.hex_74.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLocType
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaDescentIdentity
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_38.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegralBis
import Definitions.hex_5c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianPlaneUnipotentIdentityStatement
import Definitions.hex_59.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviCharacterCuspIntegralStatement
import Definitions.hex_2a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneGramRestrictionStatement
import Definitions.hex_e4.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantInducedRepEquivProductStatement
import Definitions.hex_d8.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentationRestrictionIntertwinerExistsStatement
import Definitions.hex_6c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedCharacterCompositionSeries
import Definitions.hex_d6.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeHyperbolicPlaneResidue
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.LocTypeGood
noncomputable section
open GlobalTheory GlobalTheory.LocTypeStep
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem GlobalTheory.LocTypeStep.exists_law_ne (hcm : IsCMExt F E σ) {α β : Chr F E} {v : Pl F} {τ : E →ₐ[F] Fv F v} (h : NotRealPow τ α β)
    (za zb : ℝ) : ∃ a : (Fv F v)ˣ,
      (α (GlobalTheory.JacGeom.idl hcm τ (a, 1⁻¹)) : ℂ) * (((GlobalTheory.Doubling.absE F E (GlobalTheory.JacGeom.idl hcm τ (a, 1⁻¹)) : ℝ) ^ za : ℝ) : ℂ) ≠
      (β (GlobalTheory.JacGeom.idl hcm τ (a, 1⁻¹)) : ℂ) * (((GlobalTheory.Doubling.absE F E (GlobalTheory.JacGeom.idl hcm τ (a, 1⁻¹)) : ℝ) ^ zb : ℝ) : ℂ) := by sorry
