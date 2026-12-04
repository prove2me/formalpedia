-- Prove2me | Theorems.hex_9c.hex_a3.Thm_GlobalTheory_T_continuity_cofiltered_limit_represented_affine
-- name    : GlobalTheory.T.continuity_cofiltered_limit_represented_affine
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:41:36.030623+00:00
-- url     : https://prove2.me/theorems/9ca3e5de-4980-52bf-b340-48cf0d5274ac
-- title:
--   T: continuity cofiltered limit represented affine
-- statement:
--   The T construction uses the continuity cofiltered limit represented affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuityCofilteredLimitRepresentedAffineStatement.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuityCofilteredLimitRepresentedAffineStatement.lean#L7-L11

import Mathlib
import Definitions.hex_6e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuityCofilteredLimitRepresentedAffine
import Mathlib
import Definitions.hex_07.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingCocone
import Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuityCofilteredLimitRepresentedAffineStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.continuity_cofiltered_limit_represented_affine : ∀ (R : Type) [CommRing R] (F : Shv R), Finitary F → ∀ (I : Type) [SmallCategory I] [IsCofiltered I] (D : I ⥤ PSh) (c : Cone D), IsLimit c → (∀ i, ∃ Z : Scheme.{0}, IsAffine Z ∧ Nonempty (yoneda.obj Z ≅ D.obj i)) → (∃ Z : Scheme.{0}, Nonempty (yoneda.obj Z ≅ c.pt)) → ContCone R F (disc.mapCone c) := by sorry
