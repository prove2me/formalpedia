-- Prove2me | Theorems.hex_71.hex_5b.Thm_APFPaper5_K2_recordedSideStill_of_free_reverses
-- name    : APFPaper5.K2.recordedSideStill_of_free_reverses
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-22T20:01:21.332841+00:00
-- url     : https://prove2.me/theorems/715b389c-b8fb-4a5c-875d-460eb5ea6fdb
-- title:
--   recordedSideStill of free reverses
-- statement:
--   Scope and conditions: RecordedSideStill is equivalent to true-side pinning together with NoFreeGain. Pinning yields no free gain when every record-free closed execution has a record-free return; that return is a premise. With FreeOnWords and a record floor, recorded stillness is equivalent to the positive recorded-change floor. Stillness preserves held families and recorded classes; fixing raw states additionally requires list separation. These results neither identify physical records nor supply physical reversibility.
--
--   Exact source statement:
--
--   theorem recordedSideStill_of_free_reverses
--       (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
--       (keptFrag : (g h k : Context) → Frag h k → Finset (Rec g))
--       (reads : (g : Context) → Dn g → Raw g → Bool) (listed : (g : Context) → Finset (Dn g))
--       (hP : HeldFamilyPinned step keptFrag reads listed)
--       (hrev : ∀ (g : Context) (W : Word Frag g g) (x y : Raw g),
--         keptByFragments keptFrag g W = ∅ → Executes step W x y →
--           ∃ W' : Word Frag g g, keptByFragments keptFrag g W' = ∅ ∧ Executes step W' y x) :
--       RecordedSideStill step keptFrag reads listed
--
--   Source parameters:
--
--   universe uC uF uX uR uK uD uW
--   variable {Context : Type uC} {Frag : Context → Context → Type uF} {Raw : Context → Type uX}
--     {R : Context → Type uR} {Rec : Context → Type uK} [∀ g, DecidableEq (Rec g)]
--     {Dn : Context → Type uD}
-- source:
--   ['Theorems.Thm_APFPaper5_K2_a_free_process_changes_nothing_recorded:207; USB pullbacks v58 batch B; SHA-256 bb46d3ad94f1f311b1e929628f87ed08d93697aa7f1105d1990ec9bdf398f82c']

import Definitions.hex_99.hex_51.Def_APFPaper5_K2_RecordedSideStill
import Theorems.hex_53.hex_22.Thm_APFPaper5_K2_heldFamilyPinned_iff
import Theorems.hex_db.hex_8d.Thm_APFPaper5_K2_heldFamilyPinned_of_the_floor_by_sides
import Theorems.hex_5f.hex_c1.Thm_APFPaper5_K2_holdWord_keeps_every_listed_side
import Theorems.hex_84.hex_a3.Thm_APFPaper5_K2_holdWord_keeps_the_held_family
import Theorems.hex_48.hex_a7.Thm_APFPaper5_K2_holdWord_keeps_the_recorded_class
import Theorems.hex_fc.hex_c7.Thm_APFPaper5_K2_holdWord_does_nothing_on_the_recorded_side
import Theorems.hex_22.hex_06.Thm_APFPaper5_K2_holdWord_rearrangement_trivial_on_the_recorded_side
import Theorems.hex_66.hex_20.Thm_APFPaper5_K2_no_hold_but_doing_nothing_on_the_recorded_side
set_option autoImplicit false
universe apfNative_uC apfNative_uF apfNative_uX apfNative_uK apfNative_uD

theorem APFPaper5.K2.recordedSideStill_of_free_reverses :
∀ {Context : Type apfNative_uC} {Frag : Context → Context → Type apfNative_uF} {Raw : Context → Type apfNative_uX}
  {Rec : Context → Type apfNative_uK} [inst : (g : Context) → DecidableEq.{apfNative_uK + 1} (Rec g)]
  {Dn : Context → Type apfNative_uD} (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
  (keptFrag : (g h k : Context) → Frag h k → Finset.{apfNative_uK} (Rec g))
  (reads : (g : Context) → Dn g → Raw g → Bool) (listed : (g : Context) → Finset.{apfNative_uD} (Dn g))
  (hP :
    @APFPaper5.K2.HeldFamilyPinned.{apfNative_uC, apfNative_uF, apfNative_uX, apfNative_uK, apfNative_uD} Context Frag
      Raw Rec inst Dn step keptFrag reads listed)
  (hrev :
    ∀ (g : Context) (W : @APFPaper1.Continuation.Word.{apfNative_uC, apfNative_uF} Context Frag g g) (x y : Raw g),
      @Eq.{apfNative_uK + 1} (Finset.{apfNative_uK} (Rec g))
          (@APFPaper1.Continuation.keptByFragments.{apfNative_uC, apfNative_uF, apfNative_uK} Context Frag Rec inst
            keptFrag g g g W)
          (@EmptyCollection.emptyCollection.{apfNative_uK} (Finset.{apfNative_uK} (Rec g))
            (@Finset.instEmptyCollection.{apfNative_uK} (Rec g))) →
        @APFPaper1.Continuation.Executes.{apfNative_uC, apfNative_uF, apfNative_uX} Context Frag Raw step g g W x y →
          @Exists.{max (apfNative_uC + 1) (apfNative_uF + 1)}
            (@APFPaper1.Continuation.Word.{apfNative_uC, apfNative_uF} Context Frag g g)
            fun (W' : @APFPaper1.Continuation.Word.{apfNative_uC, apfNative_uF} Context Frag g g) =>
            And
              (@Eq.{apfNative_uK + 1} (Finset.{apfNative_uK} (Rec g))
                (@APFPaper1.Continuation.keptByFragments.{apfNative_uC, apfNative_uF, apfNative_uK} Context Frag Rec
                  inst keptFrag g g g W')
                (@EmptyCollection.emptyCollection.{apfNative_uK} (Finset.{apfNative_uK} (Rec g))
                  (@Finset.instEmptyCollection.{apfNative_uK} (Rec g))))
              (@APFPaper1.Continuation.Executes.{apfNative_uC, apfNative_uF, apfNative_uX} Context Frag Raw step g g W'
                y x)),
  @APFPaper5.K2.RecordedSideStill.{apfNative_uC, apfNative_uF, apfNative_uX, apfNative_uK, apfNative_uD} Context Frag
    Raw Rec inst Dn step keptFrag reads listed := by sorry
