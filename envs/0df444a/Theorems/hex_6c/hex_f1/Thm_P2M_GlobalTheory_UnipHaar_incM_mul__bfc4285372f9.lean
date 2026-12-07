-- Prove2me | Theorems.hex_6c.hex_f1.Thm_P2M_GlobalTheory_UnipHaar_incM_mul__bfc4285372f9
-- name    : P2M_GlobalTheory_UnipHaar_incM_mul__bfc4285372f9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:27:36.983629+00:00
-- url     : https://prove2.me/theorems/6cf1f051-968a-5f91-98d4-95f0ce8474d3
-- title:
--   P2 M Global Theory Unip Haar inc M mul  bfc4285372f9: P2 M Global Theory Unip Haar inc M mul  bfc4285372f9
-- statement:
--   The P2 M Global Theory Unip Haar inc M mul  bfc4285372f9 construction uses the P2 M Global Theory Unip Haar inc M mul  bfc4285372f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianAdjointInvolution.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianAdjointInvolution.lean#L16-L17

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Idem3
import Definitions.hex_c7.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdjointInvolution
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnipHaar
noncomputable section
open GlobalTheory GlobalTheory.UnipHaar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_UnipHaar_incM_mul__bfc4285372f9 {n : ℕ} (A B : Matrix (Fin n) (Fin n) E) : incM F (A * B) = incM F A * incM F B := by sorry

alias «GlobalTheory».«UnipHaar».«incM_mul'» := P2M_GlobalTheory_UnipHaar_incM_mul__bfc4285372f9
