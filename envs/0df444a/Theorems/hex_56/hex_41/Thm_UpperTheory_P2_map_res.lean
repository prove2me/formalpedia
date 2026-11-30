-- Prove2me | Theorems.hex_56.hex_41.Thm_UpperTheory_P2_map_res
-- name    : UpperTheory.P2.map_res
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:46:09.883012+00:00
-- url     : https://prove2.me/theorems/564175c4-f760-5b11-8a9a-f7154eb06da1
-- title:
--   P2: map res
-- statement:
--   The P2 construction uses the map res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CupPullbacks/TwoDefs.lean#L117-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CupPullbacks/TwoDefs.lean#L117-L118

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

theorem UpperTheory.P2.map_res (f : E ⟶ E') (g : V ⟶ T) (x : Sx E p T) : (x.res g).map f = (x.map f).res g := by sorry
