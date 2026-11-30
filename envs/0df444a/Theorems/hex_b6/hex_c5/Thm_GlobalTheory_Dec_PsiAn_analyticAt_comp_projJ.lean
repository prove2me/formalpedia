-- Prove2me | Theorems.hex_b6.hex_c5.Thm_GlobalTheory_Dec_PsiAn_analyticAt_comp_projJ
-- name    : GlobalTheory.Dec.PsiAn.analyticAt_comp_projJ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:43:38.247536+00:00
-- url     : https://prove2.me/theorems/b6c56182-3925-54c8-8cce-7ae5ecf467ef
-- title:
--   Psi An: analytic At comp proj J
-- statement:
--   The Psi An construction uses the analytic At comp proj J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PsiEntriesRealAnalytic.lean#L207-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PsiEntriesRealAnalytic.lean#L207-L222

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_eb.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiHolomorphicNearPositiveMatricesAtOneStatement
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_64.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesRealAnalytic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Formalism.MainNotions.S Formalism.REAL
open scoped InnerProductSpace ComplexOrder ContDiff Topology Matrix.Norms.L2Operator MatrixOrder
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.PsiAn
variable {n : ℕ}

theorem GlobalTheory.Dec.PsiAn.analyticAt_comp_projJ {ε : Fin n → Bool} {f : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hf : DifferentiableOn ℂ (fun y : Fin n → Fin n → ℂ => f (Matrix.of y)) {y | Matrix.of y ∈ KC ε})
    {k : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ KC ε) : AnalyticAt ℂ (fun y => f (projJ ε y)) k := by sorry
