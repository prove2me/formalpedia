-- Prove2me | Theorems.hex_b5.hex_97.Thm_P2M_Formalism_BasicNotions_Examples__hP_withGatB_f417ed2b4aef
-- name    : P2M_Formalism_BasicNotions_Examples__hP_withGatB_f417ed2b4aef
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:59:19.272052+00:00
-- url     : https://prove2.me/theorems/b5972b07-1e6a-426e-a425-67d83822db21
-- title:
--   P2 M Formalism Basic Notions Examples  h P with Gat B f417ed2b4aef: P2 M Formalism Basic Notions Examples  h P with Gat B f417ed2b4aef
-- statement:
--   The P2 M Formalism Basic Notions Examples  h P with Gat B f417ed2b4aef construction uses the P2 M Formalism Basic Notions Examples  h P with Gat B f417ed2b4aef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/GatAdd.lean#L104-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/GatAdd.lean#L104-L104

import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_20.hex_5e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatTies
import Definitions.hex_06.hex_23.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatAdd
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.MainNotions.G Formalism.FrobeniusOrbits NumberField LevelValuationRings
variable (D : D7) {p : ℕ}
variable (h0 : ∀ u, Module.finrank ℂ (D.mem u).A.Mu0 = 0) (rOf : D.what₂.Word → ℕ → ℕ)
  (B : D.what₂.Word → ℕ → Set (HH D))
variable (u : D.what₂.Word) (w : D.what₂.places.Pl)
  (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))

theorem P2M_Formalism_BasicNotions_Examples__hP_withGatB_f417ed2b4aef (p : ℕ) : hP (withGatB D h0 rOf B) p = hP D p := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«hP_withGatB» := P2M_Formalism_BasicNotions_Examples__hP_withGatB_f417ed2b4aef
