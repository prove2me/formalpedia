-- Prove2me | Theorems.hex_7a.hex_3a.Thm_P2M_GlobalTheory_T_exists_pushout_of_nilpotent_thickenings__51240e7f8ad6
-- name    : P2M_GlobalTheory_T_exists_pushout_of_nilpotent_thickenings__51240e7f8ad6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:52:41.6277+00:00
-- url     : https://prove2.me/theorems/7a3adf27-707b-4302-8f1f-cc65c78e5c25
-- title:
--   P2 M Global Theory T exists pushout of nilpotent thickenings  51240e7f8ad6: P2 M Global Theory T exists pushout of nilpotent thickenings  51240e7f8ad6
-- statement:
--   The P2 M Global Theory T exists pushout of nilpotent thickenings  51240e7f8ad6 construction uses the P2 M Global Theory T exists pushout of nilpotent thickenings  51240e7f8ad6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPushoutOfNilpotentThickeningsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPushoutOfNilpotentThickeningsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_89.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPushoutOfNilpotentThickenings
import Mathlib
import Definitions.hex_9e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPushoutOfNilpotentThickeningsStatement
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

theorem P2M_GlobalTheory_T_exists_pushout_of_nilpotent_thickenings__51240e7f8ad6 : ∀ (Y₀ Y₁ Y₂ : Scheme.{0}) (i₁ : Y₀ ⟶ Y₁) (i₂ : Y₀ ⟶ Y₂), IsClosedImmersion i₁ → IsClosedImmersion i₂ → Surjective i₁ → Surjective i₂ → (∀ U : Y₁.Opens, IsAffineOpen U → IsNilpotent (RingHom.ker (i₁.app U).hom)) → (∀ U : Y₂.Opens, IsAffineOpen U → IsNilpotent (RingHom.ker (i₂.app U).hom)) → ∃ (Y : Scheme.{0}) (j₁ : Y₁ ⟶ Y) (j₂ : Y₂ ⟶ Y) (hw : i₁ ≫ j₁ = i₂ ≫ j₂), IsPushout i₁ i₂ j₁ j₂ ∧ IsClosedImmersion j₁ ∧ IsClosedImmersion j₂ ∧ ∀ V : Y.Opens, IsPullback (j₁.app V) (j₂.app V) (i₁.appLE (j₁ ⁻¹ᵁ V) ((i₁ ≫ j₁) ⁻¹ᵁ V) le_rfl) (i₂.appLE (j₂ ⁻¹ᵁ V) ((i₁ ≫ j₁) ⁻¹ᵁ V) (by rw [hw]; exact le_rfl)) := by sorry

alias «GlobalTheory».«T».«exists_pushout_of_nilpotent_thickenings'» := P2M_GlobalTheory_T_exists_pushout_of_nilpotent_thickenings__51240e7f8ad6
