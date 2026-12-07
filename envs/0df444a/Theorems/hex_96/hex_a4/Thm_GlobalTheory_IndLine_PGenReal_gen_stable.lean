-- Prove2me | Theorems.hex_96.hex_a4.Thm_GlobalTheory_IndLine_PGenReal_gen_stable
-- name    : GlobalTheory.IndLine.PGenReal.gen_stable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:23:14.753542+00:00
-- url     : https://prove2.me/theorems/96a4f554-441c-58fe-b76e-4dba8562e445
-- title:
--   PGen Real: gen stable
-- statement:
--   The PGen Real construction uses the gen stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBThetaUnfolding.lean#L45-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBThetaUnfolding.lean#L45-L99

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_d6.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolActs
import Definitions.hex_d1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealmapsIsomorphism
import Definitions.hex_f2.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDatumActionOfPairStatement
import Definitions.hex_61.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDecompositionUnipotentStatement
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilLineCommutatorActionStatement
import Definitions.hex_ba.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilCompactLineActionStatement
import Definitions.hex_18.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaUnfolding
import Theorems.hex_a5.hex_b2.Thm_GlobalTheory_IndLine_Iwasawa_Grading_dec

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
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IndLine GlobalTheory.IndLine.PGenReal
variable {P ι κ : Type} [AddCommGroup P] [Module ℂ P] (ρ : ι → Module.End ℂ P) (IsP : ι → Prop) (V : Submodule ℂ P)
variable {ρ IsP V}

theorem GlobalTheory.IndLine.PGenReal.gen_stable {IsK : ι → Prop} (τ : κ → Module.End ℂ P)
    (dec : ∀ i, ∃ a b c, IsP a ∧ IsP b ∧ IsK c ∧ ρ i = ρ a + ρ b + ρ c)
    (br : ∀ i j, IsK i → ∃ e, ρ i * ρ j - ρ j * ρ i = ρ e)
    (ad : ∀ k i, ∃ e, τ k * ρ i = ρ e * τ k)
    (hVK : ∀ i, IsK i → ∀ x ∈ V, ρ i x ∈ V) (hVk : ∀ k, ∀ x ∈ V, τ k x ∈ V) :
    (∀ m, ∀ i, ∀ x ∈ steps ρ IsP V m, ρ i x ∈ steps ρ IsP V (m + 1)) ∧
      ∀ m, ∀ k, ∀ x ∈ steps ρ IsP V m, τ k x ∈ steps ρ IsP V m := by sorry
