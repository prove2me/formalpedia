-- Prove2me | Theorems.hex_51.hex_b3.Thm_P2M_Formalism_BasicNotions_Examples__NZ_wd_c2435b3d2677
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_wd_c2435b3d2677
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T16:20:03.466699+00:00
-- url     : https://prove2.me/theorems/51b3b2a5-acbf-5694-bc5f-29497c97690b
-- title:
--   P2 M Formalism Basic Notions Examples  NZ wd c2435b3d2677: P2 M Formalism Basic Notions Examples  NZ wd c2435b3d2677
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ wd c2435b3d2677 construction uses the P2 M Formalism Basic Notions Examples  NZ wd c2435b3d2677 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevJ.lean#L54-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevJ.lean#L54-L61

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_wd_c2435b3d2677 (g g' : (levB P hp).Γ) (h : (levB P hp).smul g (standardTuple P) = (levB P hp).smul g' (standardTuple P)) :
    ((levB P hp).χ g : O) • (levB P hp).actX g (EV P) = ((levB P hp).χ g' : O) • (levB P hp).actX g' (EV P) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«wd» := P2M_Formalism_BasicNotions_Examples__NZ_wd_c2435b3d2677
