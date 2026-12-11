-- Prove2me | Theorems.hex_87.hex_1a.Thm_GlobalTheory_CompanionTheory_DivMult_cont_eq_div
-- name    : GlobalTheory.CompanionTheory.DivMult.cont_eq_div
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T11:18:23.331853+00:00
-- url     : https://prove2.me/theorems/871a064c-0714-5ed4-84a5-e39eebe4e337
-- title:
--   Div Mult: cont eq div
-- statement:
--   The Div Mult construction uses the cont eq div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DivisibilityStatement.lean#L78-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DivisibilityStatement.lean#L78-L86

import Mathlib
import Definitions.hex_74.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_EisensteinChartSplitting_TChartSplit
import Definitions.hex_bc.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DivisibilityStatement
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b0.hex_c5.Thm_GlobalTheory_FinWeilO_IsLatRep_cont
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter Set Metric GlobalTheory.Cont
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DivMult
variable {h F A : ℂ → ℂ} {R : ℝ}

theorem GlobalTheory.CompanionTheory.DivMult.cont_eq_div (hA : Differentiable ℂ A) (hne : ∃ z, A z ≠ 0) (hF : Differentiable ℂ F)
    (he : ∀ z : ℂ, R < z.re → F z = A z * h z) {s : ℂ} (hs : A s ≠ 0) : cont h s = F s / A s := by sorry
