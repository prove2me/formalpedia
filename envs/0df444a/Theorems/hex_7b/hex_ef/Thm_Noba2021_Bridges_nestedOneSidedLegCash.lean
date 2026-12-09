-- Prove2me | Theorems.hex_7b.hex_ef.Thm_Noba2021_Bridges_nestedOneSidedLegCash
-- name    : Noba2021.Bridges.nestedOneSidedLegCash
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:09:26.578545+00:00
-- url     : https://prove2.me/theorems/7bef52bd-7e07-556e-ba3e-8c02b777ac7f
-- title:
--   Nested barriers use the same one-sided dynamics throughout an active leg
-- statement:
--   Explicit running extrema clip the difference in upper or lower cash while the opposite regulator remains inactive.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Theorems.hex_d3.hex_db.Thm_Noba2021_Bridges_runningOverrunCompensation
import Theorems.hex_8e.hex_57.Thm_Noba2021_Bridges_oneSidedReflectionPrefix
import Mathlib
open Set Kyprianou.Ch08.StorageV2.DeterministicConstruction
set_option autoImplicit false

theorem Noba2021.Bridges.nestedOneSidedLegCash (y : ℝ → ℝ) (a T ε g : ℝ) (hg : 0 ≤ g) (hge : g ≤ ε)
    (hB₁ : ∀ t ≤ T, BddAbove ((fun s => y s-a) '' Iic t))
    (hB₂ : ∀ t ≤ T, BddAbove ((fun s => -y s) '' Iic t)) :
    let z := fun t => y t+g
    let u := fun t => rsup (fun s => y s-a) t
    let r := fun t => rsup (fun s => -y s) t
    ((∀ t ≤ T, y t + max 0 (r t) ≤ a) →
       ∀ t ≤ T, Lst y a t = 0 ∧ Lst z (a+ε) t = 0 ∧
         Rst y a t = max 0 (r t) ∧ Rst z (a+ε) t = max 0 (r t-g)) ∧
    ((∀ t ≤ T, 0 ≤ y t - max 0 (u t)) →
       ∀ t ≤ T, Rst y a t = 0 ∧ Rst z (a+ε) t = 0 ∧
         Lst y a t = max 0 (u t) ∧ Lst z (a+ε) t = max 0 (u t-(ε-g))) := by sorry
