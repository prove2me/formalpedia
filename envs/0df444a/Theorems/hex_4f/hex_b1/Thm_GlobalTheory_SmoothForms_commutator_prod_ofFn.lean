-- Prove2me | Theorems.hex_4f.hex_b1.Thm_GlobalTheory_SmoothForms_commutator_prod_ofFn
-- name    : GlobalTheory.SmoothForms.commutator_prod_ofFn
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T20:18:53.188114+00:00
-- url     : https://prove2.me/theorems/4fb10cd9-0daf-42b5-90d7-f6df6e18972f
-- title:
--   Smooth Forms: commutator prod of Fn
-- statement:
--   The Smooth Forms construction uses the commutator prod of Fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/CommutatorGlGeneratorTensorWordMapMatrixUnits.lean#L8-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/CommutatorGlGeneratorTensorWordMapMatrixUnits.lean#L8-L24

import Mathlib
import Definitions.hex_ab.hex_03.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsLieDataCircle
import Definitions.hex_92.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommutatorGlGeneratorTensorWordMapMatrixUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmoothForms NumberField Matrix
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.SmoothForms

theorem GlobalTheory.SmoothForms.commutator_prod_ofFn {A : Type} [Ring A] (x : A) :
    ∀ (d : ℕ) (f : Fin d → A), x * (List.ofFn f).prod - (List.ofFn f).prod * x =
      ∑ p, (List.ofFn (Function.update f p (x * f p - f p * x))).prod
  := by sorry
