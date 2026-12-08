-- Prove2me | Theorems.hex_68.hex_71.Thm_GlobalTheory_CuspQuot_isTest_zero
-- name    : GlobalTheory.CuspQuot.isTest_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T00:09:41.54985+00:00
-- url     : https://prove2.me/theorems/68714c3a-f67d-5be0-acaf-5c7e0e6da0de
-- title:
--   Cusp Quot: is Test zero
-- statement:
--   The Cusp Quot construction uses the is Test zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfMemWeakIn.lean#L35-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfMemWeakIn.lean#L35-L35

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_39.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousSplitCentre
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Theorems.hex_30.hex_c0.Thm_ReciprocityTheory_L2DbarEstimates_C_isTest_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Topology Formalism.L2.Host
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open scoped ContDiff InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CuspQuot
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set V} {α : V → ℂ}

theorem GlobalTheory.CuspQuot.isTest_zero : IsTest U (0 : V → ℂ) := by sorry
