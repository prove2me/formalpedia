-- Prove2me | Theorems.hex_65.hex_6d.Thm_P2M_Formalism_BasicNotions_Examples__NZ_value_standardTuple_624c24228979
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_value_standardTuple_624c24228979
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:20:02.744625+00:00
-- url     : https://prove2.me/theorems/656d95c4-6332-5172-ba2e-cd7756078d3e
-- title:
--   P2 M Formalism Basic Notions Examples  NZ value standard Tuple 624c24228979: P2 M Formalism Basic Notions Examples  NZ value standard Tuple 624c24228979
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ value standard Tuple 624c24228979 construction uses the P2 M Formalism Basic Notions Examples  NZ value standard Tuple 624c24228979 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevJ.lean#L69-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevJ.lean#L69-L74

import Definitions.hex_3c.hex_93.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevI
import Definitions.hex_23.hex_9f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevJ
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
  [CharZero Kf] (P : Places p O Kf) (hp : (p : Kf) ≠ 0)
variable (v0 : Fin P.nV)
include v0

theorem P2M_Formalism_BasicNotions_Examples__NZ_value_standardTuple_624c24228979 : valE P hp (standardTuple P) = EV P := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«value_standardTuple» := P2M_Formalism_BasicNotions_Examples__NZ_value_standardTuple_624c24228979
