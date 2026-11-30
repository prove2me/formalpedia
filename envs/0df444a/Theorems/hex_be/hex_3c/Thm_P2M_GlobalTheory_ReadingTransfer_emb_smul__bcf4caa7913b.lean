-- Prove2me | Theorems.hex_be.hex_3c.Thm_P2M_GlobalTheory_ReadingTransfer_emb_smul__bcf4caa7913b
-- name    : P2M_GlobalTheory_ReadingTransfer_emb_smul__bcf4caa7913b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:29:22.294197+00:00
-- url     : https://prove2.me/theorems/be3c9a4d-640d-4ca3-91c0-d3cc642164d7
-- title:
--   P2 M Global Theory Reading Transfer emb smul  bcf4caa7913b: P2 M Global Theory Reading Transfer emb smul  bcf4caa7913b
-- statement:
--   The P2 M Global Theory Reading Transfer emb smul  bcf4caa7913b construction uses the P2 M Global Theory Reading Transfer emb smul  bcf4caa7913b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/IndepSpanRankTransferLargeFieldComplex.lean#L66-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/IndepSpanRankTransferLargeFieldComplex.lean#L66-L69

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_a2.hex_10.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_CombBound4Of
import Definitions.hex_3c.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DescentStatementPf
import Definitions.hex_21.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LinearIndependentRingHomCompIff
import Definitions.hex_bf.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IndepSpanRankTransferLargeFieldComplex
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps GlobalTheory.Shares
open GlobalTheory GlobalTheory.ReadingTransfer
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}

theorem P2M_GlobalTheory_ReadingTransfer_emb_smul__bcf4caa7913b (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ) (a : B.KO) (F : X.Forms) :
    emb X la N (a • F) = kap X la N a • emb X la N F := by sorry

alias «GlobalTheory».«ReadingTransfer».«emb_smul'» := P2M_GlobalTheory_ReadingTransfer_emb_smul__bcf4caa7913b
