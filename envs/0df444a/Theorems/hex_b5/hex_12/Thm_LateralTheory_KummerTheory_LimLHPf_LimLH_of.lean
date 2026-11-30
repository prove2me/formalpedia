-- Prove2me | Theorems.hex_b5.hex_12.Thm_LateralTheory_KummerTheory_LimLHPf_LimLH_of
-- name    : LateralTheory.KummerTheory.LimLHPf.LimLH_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:30:44.226309+00:00
-- url     : https://prove2.me/theorems/b51215ae-a912-5512-97aa-882896f44ab8
-- title:
--   Lim LHPf: Lim LH of
-- statement:
--   The Lim LHPf construction uses the Lim LH of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/LimLHPf.lean#L146-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/LimLHPf.lean#L146-L149

import Definitions.hex_24.hex_9a.Def_Development_EtaleCohomology_KummerTheory_LimitPf
import Definitions.hex_c8.hex_e7.Def_Development_EtaleCohomology_KummerTheory_LimLHPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.LimLHPf
variable {l : ℕ} [Fact l.Prime] {X Y S : Scheme.{0}} (pX : X ⟶ S) (pY : Y ⟶ S) (n i : ℤ) (M : ℕ)
  (r : ℕ → ℕ) (c : ∀ a : ℕ, Fin (r a) → Hl l (sch.obj X) a i)

theorem LateralTheory.KummerTheory.LimLHPf.LimLH_of : LimLH := by sorry
