-- Prove2me | Theorems.hex_ce.hex_46.Thm_UpperTheory_P2_vx_res
-- name    : UpperTheory.P2.vx_res
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:46:47.132949+00:00
-- url     : https://prove2.me/theorems/ce463519-86b2-45bb-828f-16cc0cce7d4c
-- title:
--   P2: vx res
-- statement:
--   The P2 construction uses the vx res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CupPullbacks/TwoDefs.lean#L98-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CupPullbacks/TwoDefs.lean#L98-L99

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
variable {E E' : Spc} {p r : ℕ} {T V : Scheme.{0}}

theorem UpperTheory.P2.vx_res {N : ℕ} (g : V ⟶ T) (x : Sx (Dv N) p T) (k) :
    vx (x.res g) k = (Um.map N g.appTop.hom).obj (vx x k) := by sorry
