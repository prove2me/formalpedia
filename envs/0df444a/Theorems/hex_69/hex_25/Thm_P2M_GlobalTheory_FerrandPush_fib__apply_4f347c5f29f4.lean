-- Prove2me | Theorems.hex_69.hex_25.Thm_P2M_GlobalTheory_FerrandPush_fib__apply_4f347c5f29f4
-- name    : P2M_GlobalTheory_FerrandPush_fib__apply_4f347c5f29f4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:59:14.757231+00:00
-- url     : https://prove2.me/theorems/6925da3b-ef25-5f8f-bb72-16386235cedf
-- title:
--   P2 M Global Theory Ferrand Push fib  apply 4f347c5f29f4: P2 M Global Theory Ferrand Push fib  apply 4f347c5f29f4
-- statement:
--   The P2 M Global Theory Ferrand Push fib  apply 4f347c5f29f4 construction uses the P2 M Global Theory Ferrand Push fib  apply 4f347c5f29f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocalizationAwayFib.lean#L144-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocalizationAwayFib.lean#L144-L146

import Mathlib
import Definitions.hex_ae.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSchemeOfThickenings
import Definitions.hex_f3.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageUpOpen
import Definitions.hex_cd.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalizationAwayFib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.FerrandPush
variable {Y₀ Y₁ Y₂ : Scheme.{0}}
variable (i₁ : Y₀ ⟶ Y₁) (i₂ : Y₀ ⟶ Y₂) [IsClosedImmersion i₁] [Surjective i₁]
  [IsClosedImmersion i₂] [Surjective i₂]

theorem P2M_GlobalTheory_FerrandPush_fib__apply_4f347c5f29f4 (U : Y₀.Opens) (a : (fib i₁ i₂).obj (op U)) :
    ((fibπ i₁ i₂).app (op U)).hom a = (res i₁ U).hom ((cone i₁ i₂ U).fst.hom a) := by sorry

alias «GlobalTheory».«FerrandPush».«fibπ_apply» := P2M_GlobalTheory_FerrandPush_fib__apply_4f347c5f29f4
