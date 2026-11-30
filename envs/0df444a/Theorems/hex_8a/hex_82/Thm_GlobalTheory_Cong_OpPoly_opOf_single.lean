-- Prove2me | Theorems.hex_8a.hex_82.Thm_GlobalTheory_Cong_OpPoly_opOf_single
-- name    : GlobalTheory.Cong.OpPoly.opOf_single
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:54:57.511686+00:00
-- url     : https://prove2.me/theorems/8a827524-eac1-4e5c-ab93-ad1ce63c0d35
-- title:
--   Op Poly: op Of single
-- statement:
--   The Op Poly construction uses the op Of single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OpOfAevalExists.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OpOfAevalExists.lean#L18-L19

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_9c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OpOfAevalExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Cong
noncomputable section
open GlobalTheory GlobalTheory.Cong GlobalTheory.Cong.OpPoly
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)

theorem GlobalTheory.Cong.OpPoly.opOf_single (g : G) (c : ℂ) (v : V) : opOf ρ (Finsupp.single g c) v = c • ρ g v := by sorry
