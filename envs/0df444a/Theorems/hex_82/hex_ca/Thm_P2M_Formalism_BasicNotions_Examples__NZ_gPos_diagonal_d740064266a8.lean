-- Prove2me | Theorems.hex_82.hex_ca.Thm_P2M_Formalism_BasicNotions_Examples__NZ_gPos_diagonal_d740064266a8
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_gPos_diagonal_d740064266a8
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:55:57.351373+00:00
-- url     : https://prove2.me/theorems/82ca1a4b-7bb5-5309-8ff3-56e5cdd1f2da
-- title:
--   P2 M Formalism Basic Notions Examples  NZ g Pos diagonal d740064266a8: P2 M Formalism Basic Notions Examples  NZ g Pos diagonal d740064266a8
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ g Pos diagonal d740064266a8 construction uses the P2 M Formalism Basic Notions Examples  NZ g Pos diagonal d740064266a8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevI.lean#L60-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevI.lean#L60-L65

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_gPos_diagonal_d740064266a8 (v : Fin P.nV) (s : Fin (P.n' v)) (e : Fin (P.m + 1) → P.Qq v) :
    P.gPos v s (Matrix.diagonal e) = Matrix.diagonal fun a => P.ι v ((P.σ v ^ s.val) (e a)) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«gPos_diagonal» := P2M_Formalism_BasicNotions_Examples__NZ_gPos_diagonal_d740064266a8
