-- Prove2me | Theorems.hex_a1.hex_b3.Thm_GlobalTheory_Glue_EvRing_isAlgZp_gal
-- name    : GlobalTheory.Glue.EvRing.isAlgZp_gal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:46:15.573976+00:00
-- url     : https://prove2.me/theorems/a1b3667b-65d6-4400-880e-405a15a2002f
-- title:
--   Ev Ring: is Alg Zp gal
-- statement:
--   The Ev Ring construction uses the is Alg Zp gal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EvOfFintype.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EvOfFintype.lean#L65-L67

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_7b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvOfFintype
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.Glue GlobalTheory.Glue.EvRing
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]

theorem GlobalTheory.Glue.EvRing.isAlgZp_gal (g : Gal p Ω) {x : Ω} (hx : IsAlgZp p x) : IsAlgZp p (g x) := by sorry
