-- Prove2me | Theorems.hex_a2.hex_f9.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_partialH_final_eq_at_nearby_query
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.partialH_final_eq_at_nearby_query
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:08:51.065068+00:00
-- url     : https://prove2.me/theorems/a2f96629-d409-488f-a653-a5a2c25b7967
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: partial H final eq at nearby query
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the partial H final eq at nearby query property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/ExactPairCompletion.lean#L201-L224
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/ExactPairCompletion.lean#L201-L224

import Definitions.hex_97.hex_41.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_Construction
import Definitions.hex_74.hex_c0.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ExactPairCompletion
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair

theorem V7.Stage5AboveTwoLowerS5A2Envelope.partialH_final_eq_at_nearby_query (data : LowerCompletionData p d T)
    (hp : 1 ≤ p) (hT : 1 ≤ T) (hdelta : 0 < data.delta)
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
    {t : ℕ} (ht : t < T) (v : Point d) (hv : lpNorm p v ≤ data.chi) :
    data.partialH (T - 1) (data.queries t + v) =
      data.partialH t (data.queries t + v) := by sorry
