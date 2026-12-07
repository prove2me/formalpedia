-- Prove2me | Theorems.hex_7d.hex_b4.Thm_P2M_GlobalTheory_UnfoldQ_mat_mul__0f9d661a08b4
-- name    : P2M_GlobalTheory_UnfoldQ_mat_mul__0f9d661a08b4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:41:07.933315+00:00
-- url     : https://prove2.me/theorems/7db41bc9-9fde-5644-be39-9763074276cd
-- title:
--   P2 M Global Theory Unfold Q mat mul  0f9d661a08b4: P2 M Global Theory Unfold Q mat mul  0f9d661a08b4
-- statement:
--   The P2 M Global Theory Unfold Q mat mul  0f9d661a08b4 construction uses the P2 M Global Theory Unfold Q mat mul  0f9d661a08b4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarUnfolding.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarUnfolding.lean#L22-L23

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_07.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainClosure
import Definitions.hex_39.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingIntegralCountableStatement
import Definitions.hex_bd.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingInjectiveStatement
import Definitions.hex_cf.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnitaryLeviLiftStatement
import Definitions.hex_3b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviMapContinuousStatement
import Definitions.hex_8b.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalLeviClosureMemStatement
import Definitions.hex_c1.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentFundamentalDomainExistsStatement
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviUnipotentMeasureFormulaStatement
import Definitions.hex_42.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarUnfolding
import Theorems.hex_0f.hex_6c.Thm_P2M_GlobalTheory_IterBochner_mat_mul__344a6a03f821
import Theorems.hex_13.hex_6b.Thm_P2M_GlobalTheory_LeviDecomp_mat_mul__5a71f2af4bd4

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
open GlobalTheory GlobalTheory.UnfoldQ

theorem P2M_GlobalTheory_UnfoldQ_mat_mul__0f9d661a08b4 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
    {J : Matrix (Fin n) (Fin n) E} (g h : UA σ J) : mat (g * h) = mat g * mat h := by sorry

alias «GlobalTheory».«UnfoldQ».«mat_mul'» := P2M_GlobalTheory_UnfoldQ_mat_mul__0f9d661a08b4
