-- Prove2me | Theorems.hex_b4.hex_08.Thm_ssc_container_fingerprint_stream
-- name    : ssc_container_fingerprint_stream
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:11.624396+00:00
-- url     : https://prove2.me/theorems/b4088917-025e-5c5b-9fd0-7072483fcb6b
-- title:
--   Size and coverage of the fingerprint stream
-- statement:
--   The actual stream has fewer than d to the power ell outputs of size less than 2 ell d, and every original member survives in an output.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 3, Lemma 3.1

import Definitions.hex_a2.hex_69.Def_SscFamilyStream
import Definitions.hex_84.hex_00.Def_SscShrinkBudget
open Ssc

theorem ssc_container_fingerprint_stream {m ell d : ℕ} (F : Family m) (down : Downward F) (hd : 0<d)
    (few : (small F ell).card<d^ell) :
    let G := small F ell
    let q := min m (ell*d)
    let xs := (FamilyCursor.stream G).map (Shrink.output G q)
    xs.length=G.card ∧ xs.length<d^ell ∧
      (∀C∈xs,C.card<2*ell*d) ∧ ∀S∈F,∃C∈xs,S⊆C := by sorry
