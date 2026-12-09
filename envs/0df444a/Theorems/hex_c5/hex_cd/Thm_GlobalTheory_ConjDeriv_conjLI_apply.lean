-- Prove2me | Theorems.hex_c5.hex_cd.Thm_GlobalTheory_ConjDeriv_conjLI_apply
-- name    : GlobalTheory.ConjDeriv.conjLI_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T00:31:44.847341+00:00
-- url     : https://prove2.me/theorems/c5cd466b-c4c6-5e78-b542-ab55e838cbf7
-- title:
--   Conj Deriv: conj LI apply
-- statement:
--   The Conj Deriv construction uses the conj LI apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateChartDerivative.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateChartDerivative.lean#L27-L29

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAndExistsConjChart
import Definitions.hex_0c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateChartDerivative
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory.CxForm
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.ConjDeriv
open GlobalTheory.ConjChart

theorem GlobalTheory.ConjDeriv.conjLI_apply (d : ℕ) (w : V d) : conjLI d w = conjCoord d w := by sorry
