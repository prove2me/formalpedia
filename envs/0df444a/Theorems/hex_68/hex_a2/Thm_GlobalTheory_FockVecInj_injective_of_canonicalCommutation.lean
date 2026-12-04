-- Prove2me | Theorems.hex_68.hex_a2.Thm_GlobalTheory_FockVecInj_injective_of_canonicalCommutation
-- name    : GlobalTheory.FockVecInj.injective_of_canonicalCommutation
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T15:21:48.499056+00:00
-- url     : https://prove2.me/theorems/68a28cf7-f8f0-5997-a3e8-d5e3a96cc9d4
-- title:
--   Fock Vec Inj: injective of canonical Commutation
-- statement:
--   The Fock Vec Inj construction uses the injective of canonical Commutation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PureTensorOInjective.lean#L50-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PureTensorOInjective.lean#L50-L98

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_57.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRealPlaceSymplecticFormPositiveComplexStru
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_32.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsHeisenbergDerivativeLinearOperators
import Definitions.hex_8f.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeisenbergDerivativeCommutatorRelation
import Definitions.hex_44.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureTensorOInjective
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FockVecInj
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis

theorem GlobalTheory.FockVecInj.injective_of_canonicalCommutation {ι X : Type} (M : Submodule ℂ (X → ℂ)) (A : ι → (X → ℂ) → (X → ℂ))
    (a b : ι → Module.End ℂ M) (c : ι → ℂ) (hA : ∀ i (g : M), A i g = a i g)
    (haa : ∀ i j g, a i (a j g) = a j (a i g))
    (hba : ∀ i j g, b i (a j g) = a j (b i g) + (if i = j then c i else 0) • g) (hc : ∀ i, c i ≠ 0)
    (f : M) (hf : ∀ i, b i f = 0) (h0 : f ≠ 0) : Function.Injective (pureTensorL A (f : X → ℂ)) := by sorry
