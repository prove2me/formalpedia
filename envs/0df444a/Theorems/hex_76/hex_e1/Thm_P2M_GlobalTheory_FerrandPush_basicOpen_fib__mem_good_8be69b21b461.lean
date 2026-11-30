-- Prove2me | Theorems.hex_76.hex_e1.Thm_P2M_GlobalTheory_FerrandPush_basicOpen_fib__mem_good_8be69b21b461
-- name    : P2M_GlobalTheory_FerrandPush_basicOpen_fib__mem_good_8be69b21b461
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:29:44.613133+00:00
-- url     : https://prove2.me/theorems/76e1f673-d0f2-5ecc-82e9-b4fef40dbbd6
-- title:
--   P2 M Global Theory Ferrand Push basic Open fib  mem good 8be69b21b461: P2 M Global Theory Ferrand Push basic Open fib  mem good 8be69b21b461
-- statement:
--   The P2 M Global Theory Ferrand Push basic Open fib  mem good 8be69b21b461 construction uses the P2 M Global Theory Ferrand Push basic Open fib  mem good 8be69b21b461 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FerrandPushoutGoodBasicOpen.lean#L22-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FerrandPushoutGoodBasicOpen.lean#L22-L37

import Mathlib
import Definitions.hex_ae.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSchemeOfThickenings
import Definitions.hex_f3.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageUpOpen
import Definitions.hex_dc.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FerrandPushoutGoodBasicOpen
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

theorem P2M_GlobalTheory_FerrandPush_basicOpen_fib__mem_good_8be69b21b461 {Y₀ Y₁ Y₂ : Scheme.{0}} (i₁ : Y₀ ⟶ Y₁) (i₂ : Y₀ ⟶ Y₂)
    [IsClosedImmersion i₁] [Surjective i₁] [IsClosedImmersion i₂] [Surjective i₂] :
    ∀ U ∈ GlobalTheory.FerrandPush.good i₁ i₂, ∀ a : (GlobalTheory.FerrandPush.fib i₁ i₂).obj (op U),
      Y₀.basicOpen (((GlobalTheory.FerrandPush.fibπ i₁ i₂).app (op U)).hom a) ∈
        GlobalTheory.FerrandPush.good i₁ i₂ := by sorry

alias «GlobalTheory».«FerrandPush».«basicOpen_fibπ_mem_good» := P2M_GlobalTheory_FerrandPush_basicOpen_fib__mem_good_8be69b21b461
