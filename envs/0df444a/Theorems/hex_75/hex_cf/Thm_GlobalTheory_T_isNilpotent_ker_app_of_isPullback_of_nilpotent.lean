-- Prove2me | Theorems.hex_75.hex_cf.Thm_GlobalTheory_T_isNilpotent_ker_app_of_isPullback_of_nilpotent
-- name    : GlobalTheory.T.isNilpotent_ker_app_of_isPullback_of_nilpotent
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:29:42.220622+00:00
-- url     : https://prove2.me/theorems/75cfb5b2-eeb0-4a8c-9167-28451eff0eb9
-- title:
--   T: is Nilpotent ker app of is Pullback of nilpotent
-- statement:
--   The T construction uses the is Nilpotent ker app of is Pullback of nilpotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsNilpotentKerAppStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsNilpotentKerAppStatement.lean#L6-L7

import Mathlib
import Definitions.hex_5e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNilpotentKerApp
import Mathlib
import Definitions.hex_06.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNilpotentKerAppStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isNilpotent_ker_app_of_isPullback_of_nilpotent : ∀ (R₁ R₀ : CommRingCat.{0}) (g : R₁ ⟶ R₀) (Y₁ Y₀ : Scheme.{0}) (p₁ : Y₁ ⟶ Spec R₁) (p₀ : Y₀ ⟶ Spec R₀) (i : Y₀ ⟶ Y₁), IsPullback i p₀ p₁ (Spec.map g) → Function.Surjective g → IsNilpotent (RingHom.ker g.hom) → ∀ U : Y₁.Opens, IsAffineOpen U → IsNilpotent (RingHom.ker (i.app U).hom) := by sorry
