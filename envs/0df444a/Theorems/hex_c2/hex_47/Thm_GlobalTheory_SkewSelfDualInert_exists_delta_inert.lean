-- Prove2me | Theorems.hex_c2.hex_47.Thm_GlobalTheory_SkewSelfDualInert_exists_delta_inert
-- name    : GlobalTheory.SkewSelfDualInert.exists_delta_inert
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T00:40:43.826012+00:00
-- url     : https://prove2.me/theorems/c247ba10-8c5b-5f7f-8fc7-e9a7e3b8d71e
-- title:
--   Skew Self Dual Inert: exists delta inert
-- statement:
--   The Skew Self Dual Inert construction uses the exists delta inert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSkewScalarSelfDualAtPlace.lean#L210-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSkewScalarSelfDualAtPlace.lean#L210-L286

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_b8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicStabilizerInertPlace
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeSelfDualEverywhere
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSplitOrInert
import Definitions.hex_24.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegerAddConjEqOneUnramifiedCm
import Definitions.hex_ae.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfSkewHermitianSelfDualLatticeSpace
import Definitions.hex_0f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSkewScalarSelfDualAtPlace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
open GlobalTheory GlobalTheory.SkewSelfDualInert
open Formalism.UG
open scoped nonZeroDivisors

theorem GlobalTheory.SkewSelfDualInert.exists_delta_inert : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (B : Base F E), B.IsGood σ → ∀ v : Pl F, IsEmpty (E →ₐ[F] Fv F v) →
    ∃ δ : E, δ ≠ 0 ∧ σ δ = -δ ∧ ∃ m : 𝓞 F, m ∉ v.asIdeal ∧
      (∀ z : E, (∀ o : 𝓞 E, IsIntegral ℤ (Algebra.trace ℚ E ((o : E) * z))) →
        IsIntegral ℤ (((algebraMap (𝓞 F) (𝓞 E) m : 𝓞 E) : E) * δ * z)) ∧
      ∀ o : 𝓞 E, IsIntegral ℤ (Algebra.trace ℚ E ((o : E) * (((algebraMap (𝓞 F) (𝓞 E) m : 𝓞 E) : E) / δ))) := by sorry
