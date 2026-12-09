-- Prove2me | Theorems.hex_6d.hex_83.Thm_GlobalTheory_ConjDeriv_conjCoord_apply
-- name    : GlobalTheory.ConjDeriv.conjCoord_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T00:10:31.285905+00:00
-- url     : https://prove2.me/theorems/6d83ad9a-3f75-558b-ade1-24b46ea9fe94
-- title:
--   Conj Deriv: conj Coord apply
-- statement:
--   The Conj Deriv construction uses the conj Coord apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateChartDerivative.lean#L13-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateChartDerivative.lean#L13-L13

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAndExistsConjChart
import Definitions.hex_0c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateChartDerivative
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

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

theorem GlobalTheory.ConjDeriv.conjCoord_apply (d : ℕ) (w : V d) (i : Fin d) : conjCoord d w i = conj (w i) := by sorry
