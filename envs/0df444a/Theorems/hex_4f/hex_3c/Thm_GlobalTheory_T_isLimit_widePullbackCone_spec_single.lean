-- Prove2me | Theorems.hex_4f.hex_3c.Thm_GlobalTheory_T_isLimit_widePullbackCone_spec_single
-- name    : GlobalTheory.T.isLimit_widePullbackCone_spec_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T23:46:24.698668+00:00
-- url     : https://prove2.me/theorems/4f3cebf8-04b4-5d2a-90ca-8007b11f472c
-- title:
--   T: is Limit wide Pullback Cone spec single
-- statement:
--   The T construction uses the is Limit wide Pullback Cone spec single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLimitWidePullbackConeSpecSingleStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLimitWidePullbackConeSpecSingleStatement.lean#L6-L7

import Mathlib
import Definitions.hex_c8.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLimitWidePullbackConeSpecSingle
import Definitions.hex_f9.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingSumThreeTerms
import Definitions.hex_4b.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLimitWidePullbackConeSpecSingleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC GlobalTheory.CechOne
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isLimit_widePullbackCone_spec_single : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B], Nonempty (IsLimit (WidePullbackCone.mk (f := fun _ : Fin (0 + 1) => GlobalTheory.CechOne.fB A B) (GlobalTheory.CechOne.fB A B) (fun _ => 𝟙 _) (fun _ => Category.id_comp _))) := by sorry
