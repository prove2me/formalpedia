-- Prove2me | Theorems.hex_99.hex_3d.Thm_P2M_GlobalTheory_IsoPhaseVal_incM_mulVec_incV__911559cd971f
-- name    : P2M_GlobalTheory_IsoPhaseVal_incM_mulVec_incV__911559cd971f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:39:28.659928+00:00
-- url     : https://prove2.me/theorems/993db5cb-10ca-5c1c-8958-58f1a28304c8
-- title:
--   P2 M Global Theory Iso Phase Val inc M mul Vec inc V  911559cd971f: P2 M Global Theory Iso Phase Val inc M mul Vec inc V  911559cd971f
-- statement:
--   The P2 M Global Theory Iso Phase Val inc M mul Vec inc V  911559cd971f construction uses the P2 M Global Theory Iso Phase Val inc M mul Vec inc V  911559cd971f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicPhaseInverseFormula.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicPhaseInverseFormula.lean#L37-L40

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

theorem P2M_GlobalTheory_IsoPhaseVal_incM_mulVec_incV__911559cd971f {m n : ℕ} (A : Matrix (Fin m) (Fin n) E) (v : Fin n → E) :
    incM F A *ᵥ incV F v = incV F (A *ᵥ v) := by sorry

alias «GlobalTheory».«IsoPhaseVal».«incM_mulVec_incV'» := P2M_GlobalTheory_IsoPhaseVal_incM_mulVec_incV__911559cd971f
