-- Prove2me | Theorems.hex_d3.hex_d5.Thm_GlobalTheory_IrrSubImage_isIrreducible_subQuot
-- name    : GlobalTheory.IrrSubImage.isIrreducible_subQuot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:40:14.76941+00:00
-- url     : https://prove2.me/theorems/d3d55c14-b7e9-504a-af66-fbc0ef31bab3
-- title:
--   Irr Sub Image: is Irreducible sub Quot
-- statement:
--   The Irr Sub Image construction uses the is Irreducible sub Quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubquotientSemisimpleRestriction.lean#L140-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubquotientSemisimpleRestriction.lean#L140-L192

import Mathlib
import Definitions.hex_84.hex_06.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsUnitarisableOfCharIff
import Definitions.hex_03.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubquotientSemisimpleRestriction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL
open GlobalTheory GlobalTheory.IrrSubImage
variable {k H V Y Q : Type} [Field k] [Group H] [AddCommGroup V] [Module k V] [AddCommGroup Y]
  [Module k Y] [AddCommGroup Q] [Module k Q]
variable {G X : Type} [Group G] [AddCommGroup X] [Module k X]

theorem GlobalTheory.IrrSubImage.isIrreducible_subQuot {σ : Representation k G X} (M M' : Subrepresentation σ)
    (hlt : M' < M) (hmax : ∀ W : Subrepresentation σ, W < M → ¬ M' < W) :
    (subQuot M M').IsIrreducible := by sorry
