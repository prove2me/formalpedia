-- Prove2me | Theorems.hex_86.hex_1b.Thm_PI_IntegralDiscriminantMembership_mem_of_sq_mem
-- name    : PI.IntegralDiscriminantMembership.mem_of_sq_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:43:03.365132+00:00
-- url     : https://prove2.me/theorems/861b33aa-a181-5d55-9705-4b6f19f9f395
-- title:
--   Integral Discriminant Membership: mem of sq mem
-- statement:
--   The Integral Discriminant Membership construction uses the mem of sq mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityUnderRingMap/MemIntegerOfIsIntegralMap.lean#L175-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityUnderRingMap/MemIntegerOfIsIntegralMap.lean#L175-L181

import Mathlib
import Definitions.hex_53.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGDict
import Definitions.hex_0e.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityUnderRingMap_MemIntegerOfIsIntegralMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open PI PI.IntegralDiscriminantMembership
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG

theorem PI.IntegralDiscriminantMembership.mem_of_sq_mem {F : Type} [Field F] [ValuativeRel F] {y : F} (h : y ^ 2 ∈ 𝒪[F]) : y ∈ 𝒪[F] := by sorry
