-- Prove2me | Theorems.hex_d9.hex_41.Thm_GlobalTheory_StabDecInf_stab_decomp_inf
-- name    : GlobalTheory.StabDecInf.stab_decomp_inf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:07:43.885658+00:00
-- url     : https://prove2.me/theorems/d941f10f-6278-55df-ae14-39dec4c2b9f7
-- title:
--   Stab Dec Inf: stab decomp inf
-- statement:
--   The Stab Dec Inf construction uses the stab decomp inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicFixedVectorDecomposition.lean#L117-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicFixedVectorDecomposition.lean#L117-L124

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_22.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviLiftOfAdaptedPlane
import Definitions.hex_ec.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicComplementNondegenerate
import Definitions.hex_ce.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicComplementHermitian
import Definitions.hex_cd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedFiniteMapsRestriction
import Definitions.hex_ad.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicFixedVectorDecomposition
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.StabDecInf
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.StabDecInf.stab_decomp_inf : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ)
    (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    B.IsGood σ → G.IsGood B → G₁.IsGood B →
    ∀ p ∈ UAt σ G.V (evI F), mat p *ᵥ incV F H.x = incV F H.x →
      ∃ (n m : UA σ G.V.J) (g₀ : UA σ G₁.V.J), n ∈ unip σ G.V H ∧ n ∈ UAt σ G.V (evI F) ∧
        IsLevi (W₁ := G₁.V) H 1 g₀ m ∧ m ∈ UAt σ G.V (evI F) ∧ g₀ ∈ UAt σ G₁.V (evI F) ∧ p = n * m := by sorry
