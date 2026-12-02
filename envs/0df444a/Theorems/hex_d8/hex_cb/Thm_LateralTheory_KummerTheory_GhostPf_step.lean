-- Prove2me | Theorems.hex_d8.hex_cb.Thm_LateralTheory_KummerTheory_GhostPf_step
-- name    : LateralTheory.KummerTheory.GhostPf.step
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T16:14:07.046517+00:00
-- url     : https://prove2.me/theorems/d8cb4c31-492a-507a-ab39-fdf2340c2ac5
-- title:
--   Ghost Pf: step
-- statement:
--   The Ghost Pf construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/GhostPf.lean#L37-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/GhostPf.lean#L37-L49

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

theorem LateralTheory.KummerTheory.GhostPf.step (C : CochainComplex A ℤ) (N M : ℕ) {i j k l : ℤ} (_hij : i + 1 = j) (hjk : j + 1 = k)
    (hkl : k + 1 = l) (hH : N • 𝟙 (C.homology k) = 0) [Injective (C.X k)]
    (a : C.X j ⟶ C.X i) (b : C.X k ⟶ C.X j) (hab : a ≫ C.d i j + C.d j k ≫ b = M • 𝟙 (C.X j)) :
    ∃ c : C.X l ⟶ C.X k, (N • b) ≫ C.d j k + C.d k l ≫ c = (N * M) • 𝟙 (C.X k) := by sorry
