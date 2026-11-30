-- Prove2me | Theorems.hex_cf.hex_2f.Thm_P2M_Formalism_BasicNotions_Examples__NZ_bV_dom_471cb26af0f2
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_bV_dom_471cb26af0f2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:55:46.424544+00:00
-- url     : https://prove2.me/theorems/cf2f839c-06a7-5508-9b91-ea0f6ec0704b
-- title:
--   P2 M Formalism Basic Notions Examples  NZ b V dom 471cb26af0f2: P2 M Formalism Basic Notions Examples  NZ b V dom 471cb26af0f2
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ b V dom 471cb26af0f2 construction uses the P2 M Formalism Basic Notions Examples  NZ b V dom 471cb26af0f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevD.lean#L119-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevD.lean#L119-L122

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_bV_dom_471cb26af0f2 (v : Fin P.nV) (s : Fin (P.n' v)) (i : IdxV P v s) (c : ℕ) :
    (∑ a : Fin (P.m + 1) with a.val < c, rowWt i.1 a) ≤ ∑ a : Fin (P.m + 1) with a.val < c, nuV P v s a := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«bV_dom» := P2M_Formalism_BasicNotions_Examples__NZ_bV_dom_471cb26af0f2
