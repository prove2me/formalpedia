-- Prove2me | Theorems.hex_b6.hex_db.Thm_UpperTheory_Cb_FilteredPoints_closure_inj
-- name    : UpperTheory.Cb.FilteredPoints.closure_inj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:55:54.151614+00:00
-- url     : https://prove2.me/theorems/b6dbaee1-83c2-5d36-984c-2b4ef4288943
-- title:
--   Filtered Points: closure inj
-- statement:
--   The Filtered Points construction uses the closure inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/SepClosedPointFilteredEtaleColimit.lean#L160-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/SepClosedPointFilteredEtaleColimit.lean#L160-L161

import Mathlib
import Definitions.hex_31.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHSysPf
import Definitions.hex_01.hex_00.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_SepClosedPointFilteredEtaleColimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TensorProduct
noncomputable section
open UpperTheory UpperTheory.Cb UpperTheory.Cb.FilteredPoints
variable {R Ω : Type} [CommRing R] [Field Ω] [Algebra R Ω]

theorem UpperTheory.Cb.FilteredPoints.closure_inj (K : Type) [Field K] : Function.Injective (algebraMap K (AlgebraicClosure K)) := by sorry
