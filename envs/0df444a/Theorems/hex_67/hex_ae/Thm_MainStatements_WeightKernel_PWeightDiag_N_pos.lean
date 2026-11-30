-- Prove2me | Theorems.hex_67.hex_ae.Thm_MainStatements_WeightKernel_PWeightDiag_N_pos
-- name    : MainStatements.WeightKernel.PWeightDiag.N_pos
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:18:11.782946+00:00
-- url     : https://prove2.me/theorems/67ae5937-4f00-52b4-9e9b-7ce7e91d88b0
-- title:
--   PWeight Diag: N pos
-- statement:
--   The PWeight Diag construction uses the N pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PWeightDiag.lean#L31-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PWeightDiag.lean#L31-L42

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

theorem MainStatements.WeightKernel.PWeightDiag.N_pos {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : M ≠ 0) : 0 < N M := by sorry
