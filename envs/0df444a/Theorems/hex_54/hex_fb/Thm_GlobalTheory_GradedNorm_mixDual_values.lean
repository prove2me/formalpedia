-- Prove2me | Theorems.hex_54.hex_fb.Thm_GlobalTheory_GradedNorm_mixDual_values
-- name    : GlobalTheory.GradedNorm.mixDual_values
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:38:19.82539+00:00
-- url     : https://prove2.me/theorems/54fbcefa-667a-5e06-9d7a-0ddf0318c2cd
-- title:
--   Graded Norm: mix Dual values
-- statement:
--   The Graded Norm construction uses the mix Dual values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/DualGramInterpGram.lean#L139-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/DualGramInterpGram.lean#L139-L142

import Mathlib
import Definitions.hex_18.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalBoundaryMetricData
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_66.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLocalHomOfAlgebraic
import Definitions.hex_da.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBaseChange
import Definitions.hex_fe.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GradedLineBundleExists
import Definitions.hex_29.hex_55.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_LminorMapConj
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
variable {s : ℝ} {M₀ M : Matrix (Fin m) (Fin m) ℂ}

theorem GlobalTheory.GradedNorm.mixDual_values (h₀ : IsUnit M₀.det) (h : IsUnit M.det) :
    mixDual 0 M₀ M = M₀ ∧ mixDual 1 M₀ M = M ∧ mixDual s M M = M := by sorry
