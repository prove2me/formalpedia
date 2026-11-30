-- Prove2me | Theorems.hex_4c.hex_f4.Thm_APFPaper5_K2_hold_word_score_unique
-- name    : APFPaper5.K2.hold_word_score_unique
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-16T20:30:50.679562+00:00
-- url     : https://prove2.me/theorems/4cf4abcb-01ea-4e94-85c5-8ea93a6e3eb3
-- title:
--   hold word score unique
-- statement:
--   Result: hold word score unique. All parameters and hypotheses are retained in the declaration below.
--
--   ```lean
--   theorem hold_word_score_unique [Fintype ι]
--       (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop) {a : Context} (W : Word Frag a a)
--       {D : Type uD} (reads : D → Raw a → Bool) (hall : APFB02.EveryCombinationHeld reads)
--       (dist : ι → D) (hinj : Function.Injective dist) (G : ι → ι → ℝ)
--       (h h' : Raw a → Raw a) (e : ExecutesAs step W h) (e' : ExecutesAs step W h')
--       (s s' : ι → ι) (f f' : ι → Bool)
--       (r : RearrangesFamily reads dist h s f) (r' : RearrangesFamily reads dist h' s' f') :
--       holdScore G s = holdScore G s'
--   ```
--
--   Module context and limits: ExecutesAs assumes total deterministic execution as the supplied map. Rearrangement uniqueness additionally requires EveryCombinationHeld and an injective listing. The score result does not establish bills, admission, inverse-word availability or that every word is a hold.
--
--   Source scope parameters:
--
--   ```lean
--   universe uI uX uD uC uF uW
--   variable {ι : Type uI}
--   variable {Context : Type uC} {Frag : Context → Context → Type uF} {Raw : Context → Type uW}
--   ```
--
--   Public reference result; this record does not establish Foundation admission, physical K1–K4 closure, a forced transfer or Born-rule derivation.
-- source:
--   ['Theorems.Thm_APFPaper5_K2_hold_words:118; pullbacks v39; source SHA-256 d254dc07751037f56a12a4a0422a606d6d4c387d9d62de81d3c3c2aba2633784']

import Definitions.hex_8a.hex_5a.Def_APFPaper5_K2_HoldScore
import Theorems.hex_be.hex_1f.Thm_APFPaper5_K2_rearrangesFamily_id
import Theorems.hex_71.hex_ba.Thm_APFPaper5_K2_rearrangesFamily_comp
import Theorems.hex_7d.hex_f5.Thm_APFPaper5_K2_nothingDrawn_of_rearranges
import Theorems.hex_87.hex_56.Thm_APFPaper5_K2_exists_rearranges_of_nothingDrawn
import Theorems.hex_c9.hex_4d.Thm_APFPaper5_K2_heldAfter_id
import Theorems.hex_fe.hex_88.Thm_APFPaper5_K2_heldAfter_comp
import Theorems.hex_97.hex_2a.Thm_APFPaper5_K2_heldAfter_add
import Theorems.hex_5a.hex_fb.Thm_APFPaper5_K2_heldAfter_smul
import Theorems.hex_7f.hex_7c.Thm_APFPaper5_K2_heldAfter_markClass
import Theorems.hex_22.hex_ee.Thm_APFPaper5_K2_holdScore_id
import Theorems.hex_11.hex_47.Thm_APFPaper5_K2_holdScore_marks
import Theorems.hex_72.hex_f8.Thm_APFPaper5_K2_holdScore_isBilinear
import Theorems.hex_fd.hex_3e.Thm_APFPaper5_K2_holdScore_eq_sum
import Theorems.hex_c0.hex_08.Thm_APFPaper5_K2_reverse_is_inverse_of_keeps
import Theorems.hex_95.hex_fb.Thm_APFPaper5_K2_keeps_of_reverse_is_inverse
import Theorems.hex_c0.hex_0d.Thm_APFPaper5_K2_reverse_is_inverse_iff_keeps
import Theorems.hex_00.hex_c5.Thm_APFPaper5_K2_tableForm_heldAfter_of_keeps
import Theorems.hex_ba.hex_09.Thm_APFPaper5_K2_ends_reversed_of_keeps
import Theorems.hex_bb.hex_e9.Thm_APFPaper5_K2_keepsTable_diag
import Theorems.hex_09.hex_ae.Thm_APFPaper5_K2_not_keepsTable_of_diag_ne
import Theorems.hex_b4.hex_96.Thm_APFPaper5_K2_holdScoreNull_iff_tables
import Theorems.hex_ba.hex_f5.Thm_APFPaper5_K2_source_hold_score_marks
import Theorems.hex_eb.hex_97.Thm_APFPaper5_K2_source_hold_ends_reversed
import Mathlib.Data.Finset.Insert
set_option autoImplicit false
universe apfNative_uI apfNative_uD apfNative_uC apfNative_uF apfNative_uW

theorem APFPaper5.K2.hold_word_score_unique :
∀ {ι : Type apfNative_uI} {Context : Type apfNative_uC} {Frag : Context → Context → Type apfNative_uF}
  {Raw : Context → Type apfNative_uW} [inst : Fintype.{apfNative_uI} ι]
  (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop) {a : Context}
  (W : @APFPaper1.Continuation.Word.{apfNative_uC, apfNative_uF} Context Frag a a) {D : Type apfNative_uD}
  (reads : D → Raw a → Bool) (hall : @APFB02.EveryCombinationHeld.{apfNative_uW, apfNative_uD} (Raw a) D reads)
  (dist : ι → D) (hinj : @Function.Injective.{apfNative_uI + 1, apfNative_uD + 1} ι D dist) (G : ι → ι → Real)
  (h h' : Raw a → Raw a)
  (e : @APFPaper5.K2.ExecutesAs.{apfNative_uC, apfNative_uF, apfNative_uW} Context Frag Raw step a W h)
  (e' : @APFPaper5.K2.ExecutesAs.{apfNative_uC, apfNative_uF, apfNative_uW} Context Frag Raw step a W h') (s s' : ι → ι)
  (f f' : ι → Bool)
  (r : @APFPaper5.K2.RearrangesFamily.{apfNative_uI, apfNative_uW, apfNative_uD} ι (Raw a) D reads dist h s f)
  (r' : @APFPaper5.K2.RearrangesFamily.{apfNative_uI, apfNative_uW, apfNative_uD} ι (Raw a) D reads dist h' s' f'),
  @Eq.{apfNative_uI + 1} ((x y : ι → Real) → Real) (@APFPaper5.K2.holdScore.{apfNative_uI} ι inst G s)
    (@APFPaper5.K2.holdScore.{apfNative_uI} ι inst G s') := by sorry
