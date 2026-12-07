-- Prove2me | Theorems.hex_a8.hex_d9.Thm_GlobalTheory_UnrTate_completion_norms_toCompl_eq
-- name    : GlobalTheory.UnrTate.completion_norms.toCompl_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:00:27.872765+00:00
-- url     : https://prove2.me/theorems/a8d95d55-b6df-5a20-aaf1-5be0e656beb6
-- title:
--   completion norms: to Compl eq
-- statement:
--   The completion norms construction uses the to Compl eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsEvEqProdNormZpow.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsEvEqProdNormZpow.lean#L51-L56

import Mathlib
import Definitions.hex_0d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValAtOfUnder
import Definitions.hex_0f.hex_09.Def_GroundTheory_GlobalFields_SemilocalAlgebras_NormTrace
import Definitions.hex_6a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntValuationNormEqSumResidueDegreeMul
import Definitions.hex_c4.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsEvEqProdNormZpow
import Theorems.hex_b7.hex_2b.Thm_GlobalTheory_LFun_SplitChart_toCompl_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open GlobalTheory GlobalTheory.UnrTate GlobalTheory.UnrTate.completion_norms
open GroundTheory.Global.SemiLocal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.UnrTate.completion_norms.toCompl_eq (v : Pl F) (w : PlacesOver E v) (h : w.1.under (𝓞 F) = v) (y : Fv F v ⊗[F] E) :
    toCompl h y = tensorEquiv E v y w := by sorry
