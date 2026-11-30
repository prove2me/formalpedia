-- Prove2me | Theorems.hex_d5.hex_69.Thm_CompanionTheory_D_gk_admitted_CholeskyDecomposition_rev_cast
-- name    : CompanionTheory.D.gk.admitted.CholeskyDecomposition.rev_cast
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T09:29:43.097485+00:00
-- url     : https://prove2.me/theorems/d569c4a2-6ddb-4eb4-acb1-0b0f3afd4056
-- title:
--   Cholesky Decomposition: rev cast
-- statement:
--   The Cholesky Decomposition construction uses the rev cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AdmissibleSmoothVectors/IwaAll.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AdmissibleSmoothVectors/IwaAll.lean#L29-L32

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

theorem CompanionTheory.D.gk.admitted.CholeskyDecomposition.rev_cast (i : Fin n) : ((i.rev : Fin n) : ℤ) = n - 1 - i := by sorry
