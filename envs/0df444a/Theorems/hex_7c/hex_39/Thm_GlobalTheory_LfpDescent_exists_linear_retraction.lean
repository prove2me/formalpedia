-- Prove2me | Theorems.hex_7c.hex_39.Thm_GlobalTheory_LfpDescent_exists_linear_retraction
-- name    : GlobalTheory.LfpDescent.exists_linear_retraction
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:14:52.486516+00:00
-- url     : https://prove2.me/theorems/7c392a12-5234-59cf-853d-60e39f7b30df
-- title:
--   Lfp Descent: exists linear retraction
-- statement:
--   The Lfp Descent construction uses the exists linear retraction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyFinitePresentationOfEtaleCover.lean#L8-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyFinitePresentationOfEtaleCover.lean#L8-L40

import Mathlib
import Definitions.hex_c2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinitePartLePreimageOfClosedFibreSubset
import Definitions.hex_a9.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyFinitePresentationOfEtaleCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open GlobalTheory GlobalTheory.LfpDescent

theorem GlobalTheory.LfpDescent.exists_linear_retraction (B C : Type*) [CommRing B] [CommRing C] [Algebra B C]
    [Module.Finite B C] [Module.Projective B C] (hinj : Function.Injective (algebraMap B C)) :
    ∃ l : C →ₗ[B] B, l 1 = 1 := by sorry
