-- Prove2me | Theorems.hex_66.hex_05.Thm_Formalism_L2_SG_Pf_ScalKindPf_det_updateCol_last_single
-- name    : Formalism.L2.SG.Pf.ScalKindPf.det_updateCol_last_single
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:15:50.219777+00:00
-- url     : https://prove2.me/theorems/66058450-0826-5287-bf51-4377d7936d5a
-- title:
--   Scal Kind Pf: det update Col last single
-- statement:
--   The Scal Kind Pf construction uses the det update Col last single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ScalKindPf.lean#L20-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ScalKindPf.lean#L20-L32

import Mathlib
import Definitions.hex_b8.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_ExistsNeZeroMem
import Definitions.hex_18.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBAt
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_fd.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ScalKindPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ScalKindPf
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI.ScalarPairDr.W
open scoped Matrix
variable {K : Type} [Field K] {r : ℕ}

theorem Formalism.L2.SG.Pf.ScalKindPf.det_updateCol_last_single (A : Matrix (Fin (r + 1)) (Fin (r + 1)) K) (c : K) :
    (A.updateCol (Fin.last r) (Pi.single (Fin.last r) c)).det = c * (A.submatrix Fin.castSucc Fin.castSucc).det := by sorry
