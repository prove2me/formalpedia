-- Prove2me | Theorems.hex_6b.hex_81.Thm_GlobalTheory_IndLine_PGenReal_exists_gen
-- name    : GlobalTheory.IndLine.PGenReal.exists_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:24:31.985265+00:00
-- url     : https://prove2.me/theorems/6b811398-0068-5b58-beca-ed6300863d9b
-- title:
--   PGen Real: exists gen
-- statement:
--   The PGen Real construction uses the exists gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBThetaUnfolding.lean#L101-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBThetaUnfolding.lean#L101-L116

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
import Theorems.hex_b4.hex_7c.Thm_GlobalTheory_AutFunCounterexample_exists_gen
import Theorems.hex_95.hex_1a.Thm_GlobalTheory_IdealGenerator_exists_gen
import Theorems.hex_a5.hex_b2.Thm_GlobalTheory_IndLine_Iwasawa_Grading_dec
import Theorems.hex_ff.hex_3b.Thm_GlobalTheory_InertTrivial_exists_gen
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen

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

theorem GlobalTheory.IndLine.PGenReal.exists_gen {IsK : ι → Prop} (τ : κ → Module.End ℂ P)
    (dec : ∀ i, ∃ a b c, IsP a ∧ IsP b ∧ IsK c ∧ ρ i = ρ a + ρ b + ρ c)
    (br : ∀ i j, IsK i → ∃ e, ρ i * ρ j - ρ j * ρ i = ρ e)
    (ad : ∀ k i, ∃ e, τ k * ρ i = ρ e * τ k)
    (hVK : ∀ i, IsK i → ∀ x ∈ V, ρ i x ∈ V) (hVk : ∀ k, ∀ x ∈ V, τ k x ∈ V) :
    ∃ N' : Submodule ℂ P, V ≤ N' ∧ (∀ N : Submodule ℂ P, V ≤ N → (∀ i, IsP i → ∀ x ∈ N, ρ i x ∈ N) → N' ≤ N) ∧
      (∀ i, ∀ x ∈ N', ρ i x ∈ N') ∧ ∀ k, ∀ x ∈ N', τ k x ∈ N' := by sorry
