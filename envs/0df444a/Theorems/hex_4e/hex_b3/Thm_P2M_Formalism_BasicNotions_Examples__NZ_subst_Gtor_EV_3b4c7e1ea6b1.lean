-- Prove2me | Theorems.hex_4e.hex_b3.Thm_P2M_Formalism_BasicNotions_Examples__NZ_subst_Gtor_EV_3b4c7e1ea6b1
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_subst_Gtor_EV_3b4c7e1ea6b1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:55:47.908918+00:00
-- url     : https://prove2.me/theorems/4eb353ff-beb2-5fde-a14c-bed895eeeefc
-- title:
--   P2 M Formalism Basic Notions Examples  NZ subst Gtor EV 3b4c7e1ea6b1: P2 M Formalism Basic Notions Examples  NZ subst Gtor EV 3b4c7e1ea6b1
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ subst Gtor EV 3b4c7e1ea6b1 construction uses the P2 M Formalism Basic Notions Examples  NZ subst Gtor EV 3b4c7e1ea6b1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevI.lean#L94-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevI.lean#L94-L100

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_subst_Gtor_EV_3b4c7e1ea6b1 (v0 a0) :
    P.subst (Gtor P v0 a0) (EV P) = ((2 : Kf)⁻¹ ^ (LamTot P (v0, a0))) • EV P := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«subst_Gtor_EV» := P2M_Formalism_BasicNotions_Examples__NZ_subst_Gtor_EV_3b4c7e1ea6b1
