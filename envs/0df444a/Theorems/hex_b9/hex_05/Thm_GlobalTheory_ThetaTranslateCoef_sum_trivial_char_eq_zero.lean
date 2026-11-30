-- Prove2me | Theorems.hex_b9.hex_05.Thm_GlobalTheory_ThetaTranslateCoef_sum_trivial_char_eq_zero
-- name    : GlobalTheory.ThetaTranslateCoef.sum_trivial_char_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:02:12.918745+00:00
-- url     : https://prove2.me/theorems/b90517ca-7970-5406-8679-5b4b7172ec6f
-- title:
--   Theta Translate Coef: sum trivial char eq zero
-- statement:
--   The Theta Translate Coef construction uses the sum trivial char eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaTranslateCombinationCoefEqZero.lean#L11-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaTranslateCombinationCoefEqZero.lean#L11-L23

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_e0.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslateCombinationCoefEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
open GlobalTheory GlobalTheory.ThetaTranslateCoef

theorem GlobalTheory.ThetaTranslateCoef.sum_trivial_char_eq_zero {G ι : Type} [Monoid G] [Fintype ι] (κ : ι → (G →* ℂ)) (c : ι → ℂ)
    (h : ∀ y, ∑ i, c i * κ i y = 0) : ∑ i, (if κ i = 1 then c i else 0) = 0 := by sorry
