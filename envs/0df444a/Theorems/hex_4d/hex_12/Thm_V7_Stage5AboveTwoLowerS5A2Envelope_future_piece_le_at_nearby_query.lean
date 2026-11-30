-- Prove2me | Theorems.hex_4d.hex_12.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_future_piece_le_at_nearby_query
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.future_piece_le_at_nearby_query
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:08:35.113571+00:00
-- url     : https://prove2.me/theorems/4d12c766-ea76-47b4-b8fd-37a9580bb560
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: future piece le at nearby query
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the future piece le at nearby query property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/ExactPairCompletion.lean#L110-L162
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/ExactPairCompletion.lean#L110-L162

import Definitions.hex_97.hex_41.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_Construction
import Definitions.hex_74.hex_c0.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ExactPairCompletion
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair

theorem V7.Stage5AboveTwoLowerS5A2Envelope.future_piece_le_at_nearby_query (data : LowerCompletionData p d T)
    (hp : 1 ≤ p) (hdelta : 0 < data.delta)
    (hchi : data.delta = 2 * data.chi)
    (hsteps : ∀ s < T, (∀ r < s, data.sigma r ≠ data.sigma s) ∧
      (data.sigma s).val < T ∧
      (∀ j : Fin d, j.val < T → (∀ r < s, data.sigma r ≠ j) →
        |data.queries s j| ≤ |data.queries s (data.sigma s)|) ∧
      (data.xi s = 1 ∨ data.xi s = -1) ∧
      data.xi s * data.queries s (data.sigma s) =
        |data.queries s (data.sigma s)| ∧
      ResistingMaximumAt data s ∧
      (∀ x, data.partialH s x =
        max (data.partialG s x / 2) (lpNorm p x - 3 / 2)) ∧
      (∀ x, (data.partialOracle s).value x =
        data.beta * (data.kernel.smooth data.chi (data.partialH s)).value x) ∧
      (∀ x, (data.partialOracle s).gradient x =
        data.beta • (data.kernel.smooth data.chi (data.partialH s)).gradient x))
    {t i : ℕ} (ht : t < T) (hi : i < T) (hti : t < i)
    (v : Point d) (hv : lpNorm p v ≤ data.chi) :
    data.xi i * (data.queries t + v) (data.sigma i) - (i : ℝ) * data.delta ≤
      data.xi t * (data.queries t + v) (data.sigma t) - (t : ℝ) * data.delta := by sorry
