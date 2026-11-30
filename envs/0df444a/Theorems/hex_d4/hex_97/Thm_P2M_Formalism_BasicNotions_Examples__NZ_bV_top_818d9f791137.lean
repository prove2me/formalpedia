-- Prove2me | Theorems.hex_d4.hex_97.Thm_P2M_Formalism_BasicNotions_Examples__NZ_bV_top_818d9f791137
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_bV_top_818d9f791137
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:07:12.536973+00:00
-- url     : https://prove2.me/theorems/d497ce2a-6c6f-4f8b-8fd7-230965c0852d
-- title:
--   P2 M Formalism Basic Notions Examples  NZ b V top 818d9f791137: P2 M Formalism Basic Notions Examples  NZ b V top 818d9f791137
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ b V top 818d9f791137 construction uses the P2 M Formalism Basic Notions Examples  NZ b V top 818d9f791137 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevD.lean#L124-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevD.lean#L124-L144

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_bV_top_818d9f791137 (v : Fin P.nV) (s : Fin (P.n' v)) (i : IdxV P v s) (h : rowWt i.1 = nuV P v s) :
    ∃ c : Kf, bV P v s i = c • hw Kf le_rfl (nuV P v s) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«bV_top» := P2M_Formalism_BasicNotions_Examples__NZ_bV_top_818d9f791137
