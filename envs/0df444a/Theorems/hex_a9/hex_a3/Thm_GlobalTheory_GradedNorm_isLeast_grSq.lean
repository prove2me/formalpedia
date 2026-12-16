-- Prove2me | Theorems.hex_a9.hex_a3.Thm_GlobalTheory_GradedNorm_isLeast_grSq
-- name    : GlobalTheory.GradedNorm.isLeast_grSq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:39:56.521998+00:00
-- url     : https://prove2.me/theorems/a9a3aa79-c5bd-5236-95a3-dff8d90acd58
-- title:
--   Graded Norm: is Least gr Sq
-- statement:
--   The Graded Norm construction uses the is Least gr Sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/DualGramInterpGram.lean#L61-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/DualGramInterpGram.lean#L61-L102

import Mathlib
import Definitions.hex_18.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalBoundaryMetricData
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_66.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLocalHomOfAlgebraic
import Definitions.hex_da.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBaseChange
import Definitions.hex_fe.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GradedLineBundleExists
import Definitions.hex_29.hex_55.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_LminorMapConj
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GradedNorm
open Matrix ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.LieMet
open scoped ComplexOrder
variable {m : ℕ}

theorem GlobalTheory.GradedNorm.isLeast_grSq {M : Matrix (Fin m) (Fin m) ℂ} (h : M.PosDef) (i : Fin m) :
    IsLeast {a | ∃ v : Fin m → ℂ, v i = 1 ∧ (∀ k, i < k → v k = 0) ∧ a = (star v ⬝ᵥ M *ᵥ v).re} (grSq M i) := by sorry
