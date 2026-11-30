-- Prove2me | Theorems.hex_aa.hex_60.Thm_P2M_GlobalTheory_QSA_Split___one_7e60353a2a2f
-- name    : P2M_GlobalTheory_QSA_Split___one_7e60353a2a2f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:19:36.622681+00:00
-- url     : https://prove2.me/theorems/aa60ab33-7bd2-4786-820c-10e1c6ca5deb
-- title:
--   P2 M Global Theory QSA Split   one 7e60353a2a2f: P2 M Global Theory QSA Split   one 7e60353a2a2f
-- statement:
--   The P2 M Global Theory QSA Split   one 7e60353a2a2f construction uses the P2 M Global Theory QSA Split   one 7e60353a2a2f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrongApproximationNormOneSplitQuaternionAlgebra.lean#L94-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrongApproximationNormOneSplitQuaternionAlgebra.lean#L94-L95

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_d8.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuaternionSplitOfIsotropicNormStatement
import Definitions.hex_ab.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationSL2AdelesStatement
import Definitions.hex_32.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationNormOneSplitQuaternionAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.QSA GlobalTheory.Published
open Matrix
open scoped Quaternion Topology TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.QSA GlobalTheory.QSA.Split
variable {F : Type} [Field F] [NumberField F] {a b : F}
variable (φ : ℍ[F, a, b] ≃ₐ[F] Matrix (Fin 2) (Fin 2) F)

theorem P2M_GlobalTheory_QSA_Split___one_7e60353a2a2f : Ψ φ 1 = 1 := by sorry

alias «GlobalTheory».«QSA».«Split».«Ψ_one» := P2M_GlobalTheory_QSA_Split___one_7e60353a2a2f
