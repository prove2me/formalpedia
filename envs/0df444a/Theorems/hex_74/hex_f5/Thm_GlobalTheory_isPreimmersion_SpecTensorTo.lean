-- Prove2me | Theorems.hex_74.hex_f5.Thm_GlobalTheory_isPreimmersion_SpecTensorTo
-- name    : GlobalTheory.isPreimmersion_SpecTensorTo
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:28:51.148695+00:00
-- url     : https://prove2.me/theorems/74f5ffcf-d345-5137-9de5-275228eb321e
-- title:
--   Global Theory: is Preimmersion Spec Tensor To
-- statement:
--   The Global Theory construction uses the is Preimmersion Spec Tensor To property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecTensorPreimmersion.lean#L6-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecTensorPreimmersion.lean#L6-L47

import Mathlib
import Definitions.hex_15.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecTensorPreimmersion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits
open GlobalTheory

theorem GlobalTheory.isPreimmersion_SpecTensorTo :
    ∀ {X Y S : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ S) (T : Scheme.Pullback.Triplet f g),
      IsPreimmersion T.SpecTensorTo := by sorry
