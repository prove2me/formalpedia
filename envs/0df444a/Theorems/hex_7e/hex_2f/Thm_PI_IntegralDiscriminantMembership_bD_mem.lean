-- Prove2me | Theorems.hex_7e.hex_2f.Thm_PI_IntegralDiscriminantMembership_bD_mem
-- name    : PI.IntegralDiscriminantMembership.bD_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:43:32.957226+00:00
-- url     : https://prove2.me/theorems/7e2f94f3-3327-508a-8038-d874116f7a0c
-- title:
--   Integral Discriminant Membership: b D mem
-- statement:
--   The Integral Discriminant Membership construction uses the b D mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityUnderRingMap/MemIntegerOfIsIntegralMap.lean#L187-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityUnderRingMap/MemIntegerOfIsIntegralMap.lean#L187-L210

import Mathlib
import Definitions.hex_53.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGDict
import Definitions.hex_0e.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityUnderRingMap_MemIntegerOfIsIntegralMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem PI.IntegralDiscriminantMembership.bD_mem {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E) {w : E} {t n0 : F} (ht : algebraMap F E t = w + M.L.cj w)
    (hn : algebraMap F E n0 = w * M.L.cj w) (htO : t ∈ 𝒪[F]) (hnO : n0 ∈ 𝒪[F]) {a b : F}
    (hx : algebraMap F E a + algebraMap F E b * w ∈ M.L.O) : b * (t ^ 2 - 4 * n0) ∈ 𝒪[F] := by sorry
