-- Prove2me | Theorems.hex_9a.hex_ab.Thm_P2M_GlobalTheory_LeviModulus_HCoord_incM_mulVec_incV__1ef9e2b854e9
-- name    : P2M_GlobalTheory_LeviModulus_HCoord_incM_mulVec_incV__1ef9e2b854e9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:48:46.190922+00:00
-- url     : https://prove2.me/theorems/9aabbdab-f10c-5d29-b79b-8ecfd8200490
-- title:
--   P2 M Global Theory Levi Modulus HCoord inc M mul Vec inc V  1ef9e2b854e9: P2 M Global Theory Levi Modulus HCoord inc M mul Vec inc V  1ef9e2b854e9
-- statement:
--   The P2 M Global Theory Levi Modulus HCoord inc M mul Vec inc V  1ef9e2b854e9 construction uses the P2 M Global Theory Levi Modulus HCoord inc M mul Vec inc V  1ef9e2b854e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IncMMulVecIncV.lean#L149-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IncMMulVecIncV.lean#L149-L151

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousCA
import Definitions.hex_13.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NmatMulVec
import Definitions.hex_73.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IncMMulVecIncV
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.LeviModulus GlobalTheory.UnipMass
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviModulus GlobalTheory.LeviModulus.HCoord
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_LeviModulus_HCoord_incM_mulVec_incV__1ef9e2b854e9 {m n : ℕ} (A : Matrix (Fin m) (Fin n) E) (v : Fin n → E) :
    incM F A *ᵥ incV F v = incV F (A *ᵥ v) := by sorry

alias «GlobalTheory».«LeviModulus».«HCoord».«incM_mulVec_incV'» := P2M_GlobalTheory_LeviModulus_HCoord_incM_mulVec_incV__1ef9e2b854e9
