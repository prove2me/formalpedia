-- Prove2me | Theorems.hex_97.hex_b0.Thm_GlobalTheory_GaugeEx_CharLoc_psiV_twist
-- name    : GlobalTheory.GaugeEx.CharLoc.psiV_twist
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:12:29.087766+00:00
-- url     : https://prove2.me/theorems/97b04c09-7867-5f30-b4c3-3656a37ea861
-- title:
--   Char Loc: psi V twist
-- statement:
--   The Char Loc construction uses the psi V twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalComponentsNontrivialAdelicCharacter.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalComponentsNontrivialAdelicCharacter.lean#L13-L20

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_23.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyRealStatement
import Definitions.hex_77.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumPlacesEqTrace
import Definitions.hex_0a.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalComponentsNontrivialAdelicCharacter
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.CharLoc
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.GaugeEx.CharLoc.psiV_twist {ψ₀ ψ : AddChar (AF F) ℂ} {a : F} (h : ∀ x, ψ x = ψ₀ (algebraMap F (AF F) a * x))
    (v : HeightOneSpectrum (𝓞 F)) (y : Fv F v) :
    psiV F ψ v y = psiV F ψ₀ v (algebraMap F (Fv F v) a * y) := by sorry
