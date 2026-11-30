-- Prove2me | Theorems.hex_87.hex_58.Thm_CompanionTheory_D_gk_admitted_CholeskyDecomposition_pr_pr
-- name    : CompanionTheory.D.gk.admitted.CholeskyDecomposition.pr_pr
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T06:50:53.329656+00:00
-- url     : https://prove2.me/theorems/87585993-bc3a-484f-ba99-aa79083ef00e
-- title:
--   Cholesky Decomposition: pr pr
-- statement:
--   The Cholesky Decomposition construction uses the pr pr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AdmissibleSmoothVectors/IwaAll.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AdmissibleSmoothVectors/IwaAll.lean#L22-L27

import Definitions.hex_92.hex_ce.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_MapStdPoly
import Definitions.hex_95.hex_20.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_IwaCore
import Definitions.hex_ea.hex_f5.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_IwaAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.admitted
open Matrix PI.UpqRep
open CompanionTheory.D.gk.admitted.CholeskyDecomposition
variable {n : ℕ}

theorem CompanionTheory.D.gk.admitted.CholeskyDecomposition.pr_pr (ε : Fin n → Bool) (i : Fin n) : pr ε (pr ε i) = i := by sorry
