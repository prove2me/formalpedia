-- Prove2me | Theorems.hex_a3.hex_a8.Thm_LateralTheory_KummerTheory_GhostPf_homot
-- name    : LateralTheory.KummerTheory.GhostPf.homot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:21:49.496646+00:00
-- url     : https://prove2.me/theorems/a3a8ab83-a691-53dc-bbaa-eee2e909622b
-- title:
--   Ghost Pf: homot
-- statement:
--   The Ghost Pf construction uses the homot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/GhostPf.lean#L51-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/GhostPf.lean#L51-L72

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_1c.hex_cc.Def_Development_EtaleCohomology_KummerTheory_GhostPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.GhostPf
variable {A : Type*} [Category A] [Abelian A]

theorem LateralTheory.KummerTheory.GhostPf.homot (C : CochainComplex A ℤ) [C.IsStrictlyGE (-1)] (hI : ∀ j, Injective (C.X j)) (N m : ℕ)
    (hH : ∀ j : ℤ, j < m → N • 𝟙 (C.homology j) = 0) :
    ∀ n : ℕ, ∀ i j k : ℤ, i + 1 = j → j + 1 = k → j = (n : ℤ) - 1 → j < m →
      ∃ a : C.X j ⟶ C.X i, ∃ b : C.X k ⟶ C.X j, a ≫ C.d i j + C.d j k ≫ b = N ^ (n + 1) • 𝟙 (C.X j) := by sorry
