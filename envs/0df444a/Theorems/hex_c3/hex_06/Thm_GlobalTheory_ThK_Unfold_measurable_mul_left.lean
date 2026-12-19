-- Prove2me | Theorems.hex_c3.hex_06.Thm_GlobalTheory_ThK_Unfold_measurable_mul_left
-- name    : GlobalTheory.ThK.Unfold.measurable_mul_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T23:11:09.648777+00:00
-- url     : https://prove2.me/theorems/c3066a9e-493c-53f4-8ea9-f5859896e724
-- title:
--   Unfold: measurable mul left
-- statement:
--   The Unfold construction uses the measurable mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAEigenThetaTriples.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAEigenThetaTriples.lean#L18-L22

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e0.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnipotentCosetParametrizationStatement
import Definitions.hex_4a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEigenIntertwinerTripleFirstStatement
import Definitions.hex_c8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEigenIntertwinerTripleSecondStatement
import Definitions.hex_aa.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingIntegralCosetRepresentativesStatement
import Definitions.hex_8b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEigenThetaTriples
import Theorems.hex_bf.hex_c8.Thm_GlobalTheory_QDom_measurable_mul_left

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Unfold

theorem GlobalTheory.ThK.Unfold.measurable_mul_left {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (g : UA σ J) : Measurable (fun x : UA σ J => g * x) := by sorry
