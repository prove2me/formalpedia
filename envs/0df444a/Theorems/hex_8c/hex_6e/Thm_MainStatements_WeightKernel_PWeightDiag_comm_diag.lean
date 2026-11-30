-- Prove2me | Theorems.hex_8c.hex_6e.Thm_MainStatements_WeightKernel_PWeightDiag_comm_diag
-- name    : MainStatements.WeightKernel.PWeightDiag.comm_diag
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:18:18.619646+00:00
-- url     : https://prove2.me/theorems/8c6ee32f-9fd7-58ee-818f-17251bcb88f3
-- title:
--   PWeight Diag: comm diag
-- statement:
--   The PWeight Diag construction uses the comm diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PWeightDiag.lean#L54-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PWeightDiag.lean#L54-L67

import Definitions.hex_a5.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_ClosedGraph
import Definitions.hex_29.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_PWeightDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.Orb Matrix
open scoped ContDiff ComplexConjugate Pointwise
noncomputable section
open MainStatements MainStatements.WeightKernel MainStatements.WeightKernel.PWeightDiag

theorem MainStatements.WeightKernel.PWeightDiag.comm_diag {n : ℕ} (l : Fin n → ℂ) (hl : Function.Injective l) (M : Matrix (Fin n) (Fin n) ℂ)
    (h : M * diagonal l = diagonal l * M) : M = diagonal fun a => M a a := by sorry
