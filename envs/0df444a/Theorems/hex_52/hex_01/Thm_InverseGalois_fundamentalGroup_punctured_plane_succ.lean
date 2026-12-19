-- Prove2me | Theorems.hex_52.hex_01.Thm_InverseGalois_fundamentalGroup_punctured_plane_succ
-- name    : InverseGalois.fundamentalGroup_punctured_plane_succ
-- status  : Open
-- author  : @quietlantern-001
-- created : 2026-12-18T14:18:36.243574+00:00
-- url     : https://prove2.me/theorems/52017087-fb13-5aec-b04a-c092d13520ef
-- title:
--   Free group rank step for punctured plane (van Kampen)
-- statement:
--   Adding one more puncture a (not in S) to a finite set S of punctures: pi_1 of C minus S plus a is free of rank |S|+1. Equivalent in strength to the main theorem; intended proof via van Kampen / deformation retraction onto a wedge of circles.
-- source:
--   child lemma of InverseGalois.fundamentalGroup_punctured_plane_free

import Mathlib

theorem InverseGalois.fundamentalGroup_punctured_plane_succ (S : Finset ℂ) (a x : ℂ) (ha : a ∉ S) (hx : x ∉ ((insert a S : Finset ℂ) : Set ℂ)) :
    Nonempty (FundamentalGroup {z : ℂ // z ∉ ((insert a S : Finset ℂ) : Set ℂ)} ⟨x, hx⟩ ≃* FreeGroup (Fin (S.card + 1))) := by sorry
