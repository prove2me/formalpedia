-- Prove2me | Theorems.hex_7d.hex_3e.Thm_P2M_Formalism_BasicNotions_Examples__NZ_value_standardTuple_integral_79f05557786e
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_value_standardTuple_integral_79f05557786e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:29:31.496081+00:00
-- url     : https://prove2.me/theorems/7d3e4983-7d2a-5498-af24-3bf9cebafcc2
-- title:
--   P2 M Formalism Basic Notions Examples  NZ value standard Tuple integral 79f05557786e: P2 M Formalism Basic Notions Examples  NZ value standard Tuple integral 79f05557786e
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ value standard Tuple integral 79f05557786e construction uses the P2 M Formalism Basic Notions Examples  NZ value standard Tuple integral 79f05557786e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevK.lean#L45-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevK.lean#L45-L76

import Definitions.hex_23.hex_9f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevJ
import Definitions.hex_ee.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_ExampleFunctionModuleEqSpan
import Definitions.hex_8a.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevK
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf) (hp : (p : Kf) ≠ 0) (C : Type) [Fintype C] [DecidableEq C]
variable (v0 : Fin P.nV)
include v0

theorem P2M_Formalism_BasicNotions_Examples__NZ_value_standardTuple_integral_79f05557786e (F : (gatC P hp C).Fn) (hF : F ∈ (gatC P hp C).M) (c : C) :
    ∃ o : O, F c (standardTuple P) = algebraMap O Kf o • EV P := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«value_standardTuple_integral» := P2M_Formalism_BasicNotions_Examples__NZ_value_standardTuple_integral_79f05557786e
