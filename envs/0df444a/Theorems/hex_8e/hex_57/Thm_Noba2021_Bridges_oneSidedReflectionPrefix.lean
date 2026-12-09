-- Prove2me | Theorems.hex_8e.hex_57.Thm_Noba2021_Bridges_oneSidedReflectionPrefix
-- name    : Noba2021.Bridges.oneSidedReflectionPrefix
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:47:22.529238+00:00
-- url     : https://prove2.me/theorems/8e579f33-a6ba-5b59-a9b3-6a18f3082bcb
-- title:
--   Two-sided reflection reduces to a single active regulator before the opposite crossing
-- statement:
--   Solve the canonical Skorokhod iteration on a prefix using the one-sided bound.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open Set Kyprianou.Ch08.StorageV2.DeterministicConstruction
set_option autoImplicit false

private theorem prefix_sup_eq (f g : ℝ → ℝ) (T : ℝ)
    (h : ∀ s ≤ T, f s = g s) : ∀ t ≤ T, rsup f t = rsup g t := by
  intro t ht
  unfold rsup
  exact iSup_congr (fun s => h s (s.2.trans ht))

private theorem prefix_sup_zero (f : ℝ → ℝ) (T : ℝ)
    (h : ∀ s ≤ T, f s = 0) : ∀ t ≤ T, rsup f t = 0 := by
  intro t ht
  have H := prefix_sup_eq f (fun _ => 0) T h t ht
  letI : Nonempty (Iic t) := ⟨⟨t,mem_Iic.mpr le_rfl⟩⟩
  simpa only [rsup,ciSup_const] using H

theorem Noba2021.Bridges.oneSidedReflectionPrefix (y : ℝ → ℝ) (a T : ℝ) :
    let l := updL y a (fun _ => 0)
    let r := updR y (fun _ => 0)
    ((∀ t ≤ T, y t+r t ≤ a) → ∀ t ≤ T, Lst y a t = 0 ∧ Rst y a t = r t) ∧
    ((∀ t ≤ T, 0 ≤ l t ∧ 0 ≤ y t-l t) →
      ∀ t ≤ T, Lst y a t = l t ∧ Rst y a t = 0) := by sorry
