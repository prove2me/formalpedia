-- Prove2me | Theorems.hex_99.hex_55.Thm_P2M_Formalism_BasicNotions_Examples__NZ_EV_isWH_6cc4cc28691c
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_EV_isWH_6cc4cc28691c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:33:45.395306+00:00
-- url     : https://prove2.me/theorems/99556235-53f7-5c01-bd8b-353f4ec103ae
-- title:
--   P2 M Formalism Basic Notions Examples  NZ EV is WH 6cc4cc28691c: P2 M Formalism Basic Notions Examples  NZ EV is WH 6cc4cc28691c
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ EV is WH 6cc4cc28691c construction uses the P2 M Formalism Basic Notions Examples  NZ EV is WH 6cc4cc28691c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevI.lean#L88-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevI.lean#L88-L92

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_EV_isWH_6cc4cc28691c : IsWeightedHomogeneous (om P) (EV P) (LamTot P) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«EV_isWH» := P2M_Formalism_BasicNotions_Examples__NZ_EV_isWH_6cc4cc28691c
