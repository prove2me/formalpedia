-- Prove2me | Theorems.hex_87.hex_7b.Thm_GlobalTheory_Cong_OpPoly_opHom_apply
-- name    : GlobalTheory.Cong.OpPoly.opHom_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:55:05.548399+00:00
-- url     : https://prove2.me/theorems/877b6a9c-61fd-49e2-9539-f319d88e971e
-- title:
--   Op Poly: op Hom apply
-- statement:
--   The Op Poly construction uses the op Hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OpOfAevalExists.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OpOfAevalExists.lean#L14-L16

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

theorem GlobalTheory.Cong.OpPoly.opHom_apply (v : V) (F : G →₀ ℂ) : opHom ρ v F = opOf ρ F v := by sorry
