-- Prove2me | Theorems.hex_4a.hex_78.Thm_P2M_Formalism_BasicNotions_Examples__NZ_valE_mem_578b3b54bd6f
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_valE_mem_578b3b54bd6f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:20:02.248322+00:00
-- url     : https://prove2.me/theorems/4a78f861-38d9-5d45-88d5-70e3313d42f2
-- title:
--   P2 M Formalism Basic Notions Examples  NZ val E mem 578b3b54bd6f: P2 M Formalism Basic Notions Examples  NZ val E mem 578b3b54bd6f
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ val E mem 578b3b54bd6f construction uses the P2 M Formalism Basic Notions Examples  NZ val E mem 578b3b54bd6f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevJ.lean#L90-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevJ.lean#L90-L99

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_valE_mem_578b3b54bd6f (L : P.Tup) (hL : P.IsLatTup L) : valE P hp L ∈ P.HtupW L := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«valE_mem» := P2M_Formalism_BasicNotions_Examples__NZ_valE_mem_578b3b54bd6f
