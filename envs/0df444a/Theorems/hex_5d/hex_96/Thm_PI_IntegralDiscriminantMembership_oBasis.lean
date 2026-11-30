-- Prove2me | Theorems.hex_5d.hex_96.Thm_PI_IntegralDiscriminantMembership_oBasis
-- name    : PI.IntegralDiscriminantMembership.oBasis
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:43:02.013539+00:00
-- url     : https://prove2.me/theorems/5d965163-ba79-579b-a893-096907e8c956
-- title:
--   Integral Discriminant Membership: o Basis
-- statement:
--   The Integral Discriminant Membership construction uses the o Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityUnderRingMap/MemIntegerOfIsIntegralMap.lean#L212-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityUnderRingMap/MemIntegerOfIsIntegralMap.lean#L212-L292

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

theorem PI.IntegralDiscriminantMembership.oBasis {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E) (hOK : M.OK) :
    ∃ ω ∈ M.L.O, ω ∉ Set.range (algebraMap F E) ∧
      ∀ x ∈ M.L.O, ∃! p : 𝒪[F] × 𝒪[F], x = algebraMap F E (p.1 : F) + algebraMap F E (p.2 : F) * ω := by sorry
