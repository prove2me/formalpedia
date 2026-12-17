-- Prove2me | Theorems.hex_bd.hex_bd.Thm_GlobalTheory_T_archimedean_partial_fourier_surjective
-- name    : GlobalTheory.T.archimedean_partial_fourier_surjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:19:53.677486+00:00
-- url     : https://prove2.me/theorems/bdbd52cd-754b-513f-be28-162235636866
-- title:
--   T: archimedean partial fourier surjective
-- statement:
--   The T construction uses the archimedean partial fourier surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanPartialFourierSurjectiveStatement.lean#L25-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanPartialFourierSurjectiveStatement.lean#L25-L36

import Mathlib
import Definitions.hex_20.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanPartialFourierSurjective
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDblOf
import Definitions.hex_ea.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLinApply
import Definitions.hex_53.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicWeilRepSchrodingerModelUnique
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_ec.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerRestriction
import Definitions.hex_93.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarMemAdelicSchwartzSpaceNumberField
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_e7.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanPartialFourierSurjectiveStatement
import Theorems.hex_41.hex_fa.Thm_GlobalTheory_AdelicUnitaryTop_locallyCompact_finiteAdele
import Theorems.hex_f6.hex_d1.Thm_GlobalTheory_AdelicUnitaryTop_secondCountable_finiteAdele
import Theorems.hex_82.hex_a9.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_finiteAdeleRing_of_numberField
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.MixXChar GlobalTheory.DblEval
open GlobalTheory.Doubling (absE)
open scoped Classical
attribute [local instance] GlobalTheory.AdelicUnitaryTop.locallyCompact_finiteAdele
  GlobalTheory.AdelicUnitaryTop.secondCountable_finiteAdele GlobalTheory.AdelicUnitaryTop.t2Space_finiteAdeleRing_of_numberField
  GlobalTheory.DiagForm.measAf GlobalTheory.DiagForm.borelAf
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.archimedean_partial_fourier_surjective : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ],
    ∃ A : SchwartzMap (κ ⊕ κ → mixedEmbedding.mixedSpace F) ℂ →L[ℂ] SchwartzMap (κ ⊕ κ → mixedEmbedding.mixedSpace F) ℂ,
      Function.Surjective A ∧
      (∀ z : κ ⊕ κ → mixedEmbedding.mixedSpace F, ∃ x y : κ → mixedEmbedding.mixedSpace F,
        ∀ f : SchwartzMap (κ ⊕ κ → mixedEmbedding.mixedSpace F) ℂ, ∃ f₁ : SchwartzMap (κ ⊕ κ → mixedEmbedding.mixedSpace F) ℂ,
          (∀ u, f₁ u = Complex.exp (-(2 * Real.pi * Complex.I) *
              ((Algebra.trace ℝ (mixedEmbedding.mixedSpace F) (u ⬝ᵥ z) : ℝ) : ℂ)) * f u) ∧
          ∀ u, A f₁ u = Complex.exp (-(2 * Real.pi * Complex.I) *
              ((Algebra.trace ℝ (mixedEmbedding.mixedSpace F) (u ⬝ᵥ Sum.elim y (-y)) : ℝ) : ℂ)) * A f (u + Sum.elim x x)) ∧
      ∃ C : ℂ, C ≠ 0 ∧ ∀ f : SchwartzMap (κ ⊕ κ → mixedEmbedding.mixedSpace F) ℂ,
        SchwartzMap.integralCLM ℂ (MeasureTheory.volume : Measure (GlobalTheory.DiagForm.Vi F κ)) (GlobalTheory.DiagForm.compD F κ (A f)) = C * f 0 := by sorry
