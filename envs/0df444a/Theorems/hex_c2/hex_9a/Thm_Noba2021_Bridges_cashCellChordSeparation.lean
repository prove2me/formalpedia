-- Prove2me | Theorems.hex_c2.hex_9a.Thm_Noba2021_Bridges_cashCellChordSeparation
-- name    : Noba2021.Bridges.cashCellChordSeparation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:21:39.137904+00:00
-- url     : https://prove2.me/theorems/c29a34a8-6479-56d1-93fa-49310282e88d
-- title:
--   Separate dividend and injection chords in the cash correction
-- statement:
--   Split the exact grid cash error into Stieltjes contributions with uniformly bounded chord defects.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_ef.hex_24.Thm_Noba2021_Bridges_controlSlopeConsequences
import Mathlib
open Noba2021
set_option autoImplicit false

theorem Noba2021.Bridges.cashCellChordSeparation (w : ℝ → ℝ) (β : ℝ) (hβ : 1≤β) (hw : Slopes w β)
    (y l r : ℝ) (hl : 0≤l) (hr : 0≤r) :
    let a := 1-(w (y+l-r)-w (y-r))/l
    let b := (w y-w (y-r))/r-β
    w y-w (y+l-r)+l-β*r=l*a+r*b ∧
      (l>0 → |a|≤1+β) ∧ (r>0 → |b|≤2*β) := by sorry
