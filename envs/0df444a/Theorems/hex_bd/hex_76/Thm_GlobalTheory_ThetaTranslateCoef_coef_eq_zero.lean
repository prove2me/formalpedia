-- Prove2me | Theorems.hex_bd.hex_76.Thm_GlobalTheory_ThetaTranslateCoef_coef_eq_zero
-- name    : GlobalTheory.ThetaTranslateCoef.coef_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:27:18.43941+00:00
-- url     : https://prove2.me/theorems/bd761faf-1c81-5ece-bd35-558f47309650
-- title:
--   Theta Translate Coef: coef eq zero
-- statement:
--   The Theta Translate Coef construction uses the coef eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaTranslateCombinationCoefEqZero.lean#L59-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaTranslateCombinationCoefEqZero.lean#L59-L89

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

theorem GlobalTheory.ThetaTranslateCoef.coef_eq_zero : ∀ (D : D7) (T : Tor D) (N N' : ℕ) (A : AddSubgroup (VC D N N')), Nice D T A →
    ∀ e ∈ ThSp D T A, e ≠ 0 → ∀ (ι : Type) [Fintype ι] (a : ι → ℂ) (z : ι → VC D N N'),
      (∀ v, ∑ i, a i * Wd D T (z i) e v = 0) → ∑ i, (if z i ∈ A then a i else 0) = 0 := by sorry
