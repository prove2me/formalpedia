-- Prove2me | Theorems.hex_b1.hex_8f.Thm_P2M_Formalism_BasicNotions_Examples__NZ_tor_mem_d0b49080fd71
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_tor_mem_d0b49080fd71
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:07:56.278505+00:00
-- url     : https://prove2.me/theorems/b18f13d6-746d-4345-b707-04ff6c454422
-- title:
--   P2 M Formalism Basic Notions Examples  NZ tor mem d0b49080fd71: P2 M Formalism Basic Notions Examples  NZ tor mem d0b49080fd71
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ tor mem d0b49080fd71 construction uses the P2 M Formalism Basic Notions Examples  NZ tor mem d0b49080fd71 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevI.lean#L102-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevI.lean#L102-L116

import Definitions.hex_7c.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevH
import Definitions.hex_3c.hex_93.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevI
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
  [CharZero Kf] (P : Places p O Kf) (hp : (p : Kf) ≠ 0)

theorem P2M_Formalism_BasicNotions_Examples__NZ_tor_mem_d0b49080fd71 (v0 : Fin P.nV) (a0 : Fin (P.m + 1)) :
    ∃ u : Oˣ, (torM P v0 a0, u) ∈ Γsub P hp ∧
      P.natAct (torM P v0 a0) (EV P) = algebraMap O Kf ((u⁻¹ : Oˣ) : O) • EV P := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«tor_mem» := P2M_Formalism_BasicNotions_Examples__NZ_tor_mem_d0b49080fd71
