-- Prove2me | Theorems.hex_4e.hex_aa.Thm_UpperTheory_P2_single_ext
-- name    : UpperTheory.P2.single_ext
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:44:55.896131+00:00
-- url     : https://prove2.me/theorems/4eaa4411-8bd3-56f8-8a2b-237a0a959fba
-- title:
--   P2: single ext
-- statement:
--   The P2 construction uses the single ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CupPullbacks/TwoDefs.lean#L249-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CupPullbacks/TwoDefs.lean#L249-L253

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_6d.hex_a8.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
open UpperTheory UpperTheory.P2
variable {N p : ℕ} {T : Scheme.{0}}

theorem UpperTheory.P2.single_ext {G J : Type} [Monoid G] [Category J] (F F' : J ⥤ SingleObj G)
    (h : ∀ (i j : J) (f : i ⟶ j), F.map f = F'.map f) : F = F' := by sorry
