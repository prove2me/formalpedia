-- Prove2me | Theorems.hex_b7.hex_20.Thm_Formalism_L2_SG_Pf_ScalKindPf_cramer_last
-- name    : Formalism.L2.SG.Pf.ScalKindPf.cramer_last
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:22:01.070432+00:00
-- url     : https://prove2.me/theorems/b7203c40-5c14-583c-9f88-6b3e3eab2809
-- title:
--   Scal Kind Pf: cramer last
-- statement:
--   The Scal Kind Pf construction uses the cramer last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ScalKindPf.lean#L34-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ScalKindPf.lean#L34-L42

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

theorem Formalism.L2.SG.Pf.ScalKindPf.cramer_last (A : Matrix (Fin (r + 1)) (Fin (r + 1)) K) (v : Fin (r + 1) → K) (c : K)
    (h : A *ᵥ v = Pi.single (Fin.last r) c) :
    A.det * v (Fin.last r) = c * (A.submatrix Fin.castSucc Fin.castSucc).det := by sorry
