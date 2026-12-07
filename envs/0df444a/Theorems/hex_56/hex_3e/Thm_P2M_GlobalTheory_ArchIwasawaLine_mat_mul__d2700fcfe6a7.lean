-- Prove2me | Theorems.hex_56.hex_3e.Thm_P2M_GlobalTheory_ArchIwasawaLine_mat_mul__d2700fcfe6a7
-- name    : P2M_GlobalTheory_ArchIwasawaLine_mat_mul__d2700fcfe6a7
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T21:48:56.793484+00:00
-- url     : https://prove2.me/theorems/563e83de-856d-597c-b06e-85f6fb93aee7
-- title:
--   P2 M Global Theory Arch Iwasawa Line mat mul  d2700fcfe6a7: P2 M Global Theory Arch Iwasawa Line mat mul  d2700fcfe6a7
-- statement:
--   The P2 M Global Theory Arch Iwasawa Line mat mul  d2700fcfe6a7 construction uses the P2 M Global Theory Arch Iwasawa Line mat mul  d2700fcfe6a7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaDecompInfiniteIsotropic.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaDecompInfiniteIsotropic.lean#L20-L21

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_2f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealPlaceComponentAdeleConjugationEqComplexConj
import Definitions.hex_f8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxAdaptedPlaneEvaluation
import Definitions.hex_d8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StabiliserEqCentraliserCartan
import Definitions.hex_14.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicColumnsRingIsoComplex
import Definitions.hex_20.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueArchimedeanMatrixAdeleExtensionOfCom
import Definitions.hex_e1.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAtOfPiInf
import Definitions.hex_9a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAtEvIPiInfEq
import Definitions.hex_28.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianIsotropicVectorCartanStatement
import Definitions.hex_4c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanUnitaryApproximationStatement
import Definitions.hex_02.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleWithArchimedeanComponentsStatement
import Definitions.hex_53.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompInfiniteIsotropic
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ArchIwasawaLine

theorem P2M_GlobalTheory_ArchIwasawaLine_mat_mul__d2700fcfe6a7 {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
    {J : Matrix (Fin n) (Fin n) E} (g h : UA σ J) : mat (g * h) = mat g * mat h := by sorry

alias «GlobalTheory».«ArchIwasawaLine».«mat_mul'» := P2M_GlobalTheory_ArchIwasawaLine_mat_mul__d2700fcfe6a7
