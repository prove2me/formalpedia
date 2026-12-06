-- Prove2me | Theorems.hex_b4.hex_f6.Thm_P2M_GlobalTheory_IsoPhaseVal_cA_inclR__f6cd35099591
-- name    : P2M_GlobalTheory_IsoPhaseVal_cA_inclR__f6cd35099591
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:39:16.06568+00:00
-- url     : https://prove2.me/theorems/b4f63707-1bce-5e2d-9ccb-dee0f2429d91
-- title:
--   P2 M Global Theory Iso Phase Val c A incl R  f6cd35099591: P2 M Global Theory Iso Phase Val c A incl R  f6cd35099591
-- statement:
--   The P2 M Global Theory Iso Phase Val c A incl R  f6cd35099591 construction uses the P2 M Global Theory Iso Phase Val c A incl R  f6cd35099591 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicPhaseInverseFormula.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicPhaseInverseFormula.lean#L17-L19

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqZeroOfMulRight
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_78.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPhaseInverseFormula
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
noncomputable section
open GlobalTheory GlobalTheory.IsoPhaseVal
open GlobalTheory.UnipMass
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_IsoPhaseVal_cA_inclR__f6cd35099591 (σ : E →ₐ[F] E) (a : E) : cA σ (inclR (F := F) (AF F) a) = inclR (F := F) (AF F) (σ a) := by sorry

alias «GlobalTheory».«IsoPhaseVal».«cA_inclR'» := P2M_GlobalTheory_IsoPhaseVal_cA_inclR__f6cd35099591
