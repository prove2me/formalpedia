-- Prove2me | Theorems.hex_68.hex_45.Thm_P2M_Formalism_BasicNotions_Examples__NZ_bV_ne_e17c006181d9
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_bV_ne_e17c006181d9
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:18:31.600173+00:00
-- url     : https://prove2.me/theorems/6845c29f-6083-5fbb-bd1b-ff047ead9a9d
-- title:
--   P2 M Formalism Basic Notions Examples  NZ b V ne e17c006181d9: P2 M Formalism Basic Notions Examples  NZ b V ne e17c006181d9
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ b V ne e17c006181d9 construction uses the P2 M Formalism Basic Notions Examples  NZ b V ne e17c006181d9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevD.lean#L111-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevD.lean#L111-L117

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_bV_ne_e17c006181d9 (v : Fin P.nV) (s : Fin (P.n' v)) (i : IdxV P v s) : bV P v s i ≠ 0 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«bV_ne» := P2M_Formalism_BasicNotions_Examples__NZ_bV_ne_e17c006181d9
