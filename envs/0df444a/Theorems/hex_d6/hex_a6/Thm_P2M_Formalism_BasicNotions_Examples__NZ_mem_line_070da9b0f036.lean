-- Prove2me | Theorems.hex_d6.hex_a6.Thm_P2M_Formalism_BasicNotions_Examples__NZ_mem_line_070da9b0f036
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_mem_line_070da9b0f036
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:55:33.203194+00:00
-- url     : https://prove2.me/theorems/d6a6665b-6a77-5ebd-9535-b538f391ec57
-- title:
--   P2 M Formalism Basic Notions Examples  NZ mem line 070da9b0f036: P2 M Formalism Basic Notions Examples  NZ mem line 070da9b0f036
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ mem line 070da9b0f036 construction uses the P2 M Formalism Basic Notions Examples  NZ mem line 070da9b0f036 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevD.lean#L153-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevD.lean#L153-L203

import Definitions.hex_75.hex_e0.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevC
import Definitions.hex_d6.hex_c3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevD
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
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf)

theorem P2M_Formalism_BasicNotions_Examples__NZ_mem_line_070da9b0f036 (e : P.Xsp) (he : e ∈ Submodule.span Kf (Set.range (BI P)))
    (hwt : IsWeightedHomogeneous (om P) e (LamTot P)) : ∃ c : Kf, e = c • EV P := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«mem_line» := P2M_Formalism_BasicNotions_Examples__NZ_mem_line_070da9b0f036
