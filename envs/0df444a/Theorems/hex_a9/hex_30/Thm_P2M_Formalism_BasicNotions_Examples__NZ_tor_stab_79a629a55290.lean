-- Prove2me | Theorems.hex_a9.hex_30.Thm_P2M_Formalism_BasicNotions_Examples__NZ_tor_stab_79a629a55290
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_tor_stab_79a629a55290
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:55:54.02016+00:00
-- url     : https://prove2.me/theorems/a930f4be-04c5-5d7d-8fa7-b7919bcf82e4
-- title:
--   P2 M Formalism Basic Notions Examples  NZ tor stab 79a629a55290: P2 M Formalism Basic Notions Examples  NZ tor stab 79a629a55290
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ tor stab 79a629a55290 construction uses the P2 M Formalism Basic Notions Examples  NZ tor stab 79a629a55290 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevI.lean#L118-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevI.lean#L118-L138

import Definitions.hex_7c.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevH
import Definitions.hex_3c.hex_93.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevI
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

theorem P2M_Formalism_BasicNotions_Examples__NZ_tor_stab_79a629a55290 (v0 a0) (u : Oˣ) (hu : (torM P v0 a0, u) ∈ Γsub P hp) :
    (levB P hp).smul ⟨(torM P v0 a0, u), hu⟩ (standardTuple P) = standardTuple P := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«tor_stab» := P2M_Formalism_BasicNotions_Examples__NZ_tor_stab_79a629a55290
