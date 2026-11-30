-- Prove2me | Theorems.hex_81.hex_b5.Thm_GlobalTheory_Mem_Per_isHalfPt_iff
-- name    : GlobalTheory.Mem.Per.isHalfPt_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:51:08.281218+00:00
-- url     : https://prove2.me/theorems/81b53a50-1ca1-5908-9d23-44f0cc068074
-- title:
--   Per: is Half Pt iff
-- statement:
--   The Per construction uses the is Half Pt iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsHalfPtIff.lean#L63-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsHalfPtIff.lean#L63-L63

import Mathlib
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_ae.hex_29.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsHalfPtIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric NumberField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Per
variable {R : Ranks} (H : Host R) {LL : Type} [Field LL] [NumberField LL]

theorem GlobalTheory.Mem.Per.isHalfPt_iff (D : D7) (Λ : AddSubgroup ℂ) (t : ℂ) : IsHalfPt D.host.d Λ t ↔ GL3Theta.IsTwoTorsionPointUnkilled D Λ t := by sorry
