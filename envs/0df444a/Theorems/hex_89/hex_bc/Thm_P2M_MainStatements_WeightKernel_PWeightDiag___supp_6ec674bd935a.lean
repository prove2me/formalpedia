-- Prove2me | Theorems.hex_89.hex_bc.Thm_P2M_MainStatements_WeightKernel_PWeightDiag___supp_6ec674bd935a
-- name    : P2M_MainStatements_WeightKernel_PWeightDiag___supp_6ec674bd935a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:18:57.121921+00:00
-- url     : https://prove2.me/theorems/89bcde05-6435-5ab2-908b-ae0fcc52ef26
-- title:
--   P2 M Main Statements Weight Kernel PWeight Diag   supp 6ec674bd935a: P2 M Main Statements Weight Kernel PWeight Diag   supp 6ec674bd935a
-- statement:
--   The P2 M Main Statements Weight Kernel PWeight Diag   supp 6ec674bd935a construction uses the P2 M Main Statements Weight Kernel PWeight Diag   supp 6ec674bd935a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PWeightDiag.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PWeightDiag.lean#L19-L23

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

theorem P2M_MainStatements_WeightKernel_PWeightDiag___supp_6ec674bd935a {x : ℝ} (h : θ x ≠ 0) : 1/2 ≤ x ∧ x ≤ 3/2 := by sorry

alias «MainStatements».«WeightKernel».«PWeightDiag».«θ_supp» := P2M_MainStatements_WeightKernel_PWeightDiag___supp_6ec674bd935a
