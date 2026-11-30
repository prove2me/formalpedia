-- Prove2me | Theorems.hex_be.hex_b2.Thm_GlobalTheory_BK_xiExt_mem_Lk_iff
-- name    : GlobalTheory.BK.xiExt_mem_Lk_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:28:37.09239+00:00
-- url     : https://prove2.me/theorems/beb247a0-aca3-4190-9f1c-e24724eb7087
-- title:
--   BK: xi Ext mem Lk iff
-- statement:
--   The BK construction uses the xi Ext mem Lk iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinXiExtMemRigidTensorIff.lean#L167-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinXiExtMemRigidTensorIff.lean#L167-L182

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_a3.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusMemRigidFunctionsOfMemInvertEisensteinStatement
import Definitions.hex_69.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRigidFunctionsClosedDiscOfAdicLimitStatement
import Definitions.hex_2a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TendstoConstPowMulPowPowZeroStatement
import Definitions.hex_56.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusRecursionDifferencesDecayGaussNormStatement
import Definitions.hex_99.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinXiExtMemRigidTensorIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Filter Topology
open PowerSeries GlobalTheory.BK

theorem GlobalTheory.BK.xiExt_mem_Lk_iff : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] (P : PhiMod O K l e a ι) (k : ℝ), 1 / ((e : ℝ) * l) < k → ∀ w : Vec K a ι, P.xiExt w ∈ P.Lk k ↔ w ∈ P.Mext (R O K l k) := by sorry
