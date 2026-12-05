-- Prove2me | Theorems.hex_5f.hex_9b.Thm_P2M_GlobalTheory_HQStepBlocks_submatrix_mul__4263ef393601
-- name    : P2M_GlobalTheory_HQStepBlocks_submatrix_mul__4263ef393601
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:49.655195+00:00
-- url     : https://prove2.me/theorems/5f9beb16-d2d8-5a9e-b5f0-ae01414d52b8
-- title:
--   P2 M Global Theory HQStep Blocks submatrix mul  4263ef393601: P2 M Global Theory HQStep Blocks submatrix mul  4263ef393601
-- statement:
--   The P2 M Global Theory HQStep Blocks submatrix mul  4263ef393601 construction uses the P2 M Global Theory HQStep Blocks submatrix mul  4263ef393601 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockUpperTriangularGLMulDetInv.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockUpperTriangularGLMulDetInv.lean#L18-L21

import Mathlib
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_27.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsUnrM
import Definitions.hex_60.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsNrm
import Definitions.hex_b9.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAddHaarCompletionIntegralMatricesVolOne
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_ca.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockUpperTriangularGLMulDetInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
open GlobalTheory GlobalTheory.HQStepBlocks
variable {F : Type} [Field F] {r c : ℕ}

theorem P2M_GlobalTheory_HQStepBlocks_submatrix_mul__4263ef393601 (x y : Matrix (Fin (r + c)) (Fin (r + c)) F) :
    (x * y).submatrix finSumFinEquiv finSumFinEquiv =
      x.submatrix finSumFinEquiv finSumFinEquiv * y.submatrix finSumFinEquiv finSumFinEquiv := by sorry

alias «GlobalTheory».«HQStepBlocks».«submatrix_mul'» := P2M_GlobalTheory_HQStepBlocks_submatrix_mul__4263ef393601
