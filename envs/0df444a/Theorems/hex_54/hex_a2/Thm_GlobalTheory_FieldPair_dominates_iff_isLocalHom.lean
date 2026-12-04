-- Prove2me | Theorems.hex_54.hex_a2.Thm_GlobalTheory_FieldPair_dominates_iff_isLocalHom
-- name    : GlobalTheory.FieldPair.dominates_iff_isLocalHom
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:52:58.137411+00:00
-- url     : https://prove2.me/theorems/54a2d7cf-a916-508e-895a-ec675397bf6e
-- title:
--   Field Pair: dominates iff is Local Hom
-- statement:
--   The Field Pair construction uses the dominates iff is Local Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DominatesIffIsLocalHom.lean#L184-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DominatesIffIsLocalHom.lean#L184-L194

import Mathlib
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_bc.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DominatesIffIsLocalHom
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_8d.hex_8d.Thm_ReciprocityTheory_MultiplicativeHeights_BlockPoly_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair
variable {k K L : Type} [Field k] [Field K] [Field L]

theorem GlobalTheory.FieldPair.dominates_iff_isLocalHom {ρ : K →+* L} {B : Subring L} {O : Subring K} :
    Dominates ρ B O ↔ ∃ h : ∀ f ∈ O, ρ f ∈ B, IsLocalHom (ρ.restrict O B h) := by sorry
