-- Prove2me | Theorems.hex_9c.hex_fa.Thm_GlobalTheory_T_ferrandPush_res_surjective_and_isNilpotent_ker
-- name    : GlobalTheory.T.ferrandPush_res_surjective_and_isNilpotent_ker
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:03:15.296215+00:00
-- url     : https://prove2.me/theorems/9cfaef70-258f-49e9-ad15-6bfc906227b0
-- title:
--   T: ferrand Push res surjective and is Nilpotent ker
-- statement:
--   The T construction uses the ferrand Push res surjective and is Nilpotent ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ResSurjectiveNilpotentKerStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ResSurjectiveNilpotentKerStatement.lean#L8-L9

import Mathlib
import Definitions.hex_82.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResSurjectiveNilpotentKer
import Mathlib
import Definitions.hex_ae.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSchemeOfThickenings
import Definitions.hex_f3.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageUpOpen
import Definitions.hex_3b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResSurjectiveNilpotentKerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ferrandPush_res_surjective_and_isNilpotent_ker : ∀ {Y₀ Y₁ : Scheme.{0}} (i : Y₀ ⟶ Y₁) [IsClosedImmersion i] [Surjective i], (∀ U : Y₁.Opens, IsAffineOpen U → IsNilpotent (RingHom.ker (i.app U).hom)) → ∀ U : Y₀.Opens, IsAffineOpen (GlobalTheory.FerrandPush.upOpen i U) → Function.Surjective (GlobalTheory.FerrandPush.res i U).hom ∧ IsNilpotent (RingHom.ker (GlobalTheory.FerrandPush.res i U).hom) := by sorry
