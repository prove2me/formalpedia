-- Prove2me | Theorems.hex_70.hex_9d.Thm_GlobalTheory_SWQ_Model_exists_inf
-- name    : GlobalTheory.SWQ.Model.exists_inf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T20:45:55.476539+00:00
-- url     : https://prove2.me/theorems/709d9cf3-8e35-598a-96e7-03ebe5e4c09d
-- title:
--   Model: exists inf
-- statement:
--   The Model construction uses the exists inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/NullOfFiniteCurve.lean#L136-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/NullOfFiniteCurve.lean#L136-L200

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_18.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFibreFamilyHermitianLengthInfiniteAdeles
import Definitions.hex_0c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueSelfDualMeasuresFinitePlace
import Definitions.hex_07.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueSelfDualHaarMeasureInfiniteAdeles
import Definitions.hex_1a.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNontrivialAdeleCharTrivialOnTotallyReal
import Definitions.hex_0a.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalComponentsNontrivialAdelicCharacter
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MeanSquareAddFundamentalDomainOfCocompact
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_fc.hex_79.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsNhdsZeroPrincipalEqZero
import Definitions.hex_9f.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NullOfFiniteCurve
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SWQ GlobalTheory.SWQ.Model
open scoped TensorProduct NNReal ENNReal Pointwise
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
variable {F : Type} [Field F] [NumberField F] {N : ℕ}

theorem GlobalTheory.SWQ.Model.exists_inf (ψ : AddChar (AF F) ℂ) [IsTotallyReal F] (hψ : IsCharAF F ψ) (a : Fin N → F)
    (ha : ∀ l, a l ≠ 0) (hN : 0 < N) :
    ∃ (μ : Measure (Fin N → Ainf F)) (ν : Measure (Ainf F)) (f : Ainf F → Measure (Fin N → Ainf F)),
      SelfDual μ (fun x y => psiInf F ψ (Bd (Ainf F) a x y)) ∧ SdR (Ainf F) (psiInf F ψ) ν ∧
      IsFibreFamily μ (qd (Ainf F) a) id Set.univ ν {c : Ainf F | ∀ w, c w ≠ 0} f := by sorry
