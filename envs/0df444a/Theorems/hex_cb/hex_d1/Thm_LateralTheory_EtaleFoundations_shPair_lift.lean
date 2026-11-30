-- Prove2me | Theorems.hex_cb.hex_d1.Thm_LateralTheory_EtaleFoundations_shPair_lift
-- name    : LateralTheory.EtaleFoundations.shPair_lift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:30:06.647269+00:00
-- url     : https://prove2.me/theorems/cbd1829d-b7a4-5778-8b05-053bcecb0f82
-- title:
--   Etale Foundations: sh Pair lift
-- statement:
--   The Etale Foundations construction uses the sh Pair lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TtTensExPfSh.lean#L49-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TtTensExPfSh.lean#L49-L53

import Definitions.hex_67.hex_fe.Def_Development_EtaleCohomology_TateTwists_TtTensExPfLoc
import Definitions.hex_c7.hex_73.Def_Development_EtaleCohomology_TateTwists_TtTensExPfSh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped DirectSum TensorProduct
open LateralTheory LateralTheory.EtaleFoundations
variable {R : Type} [CommRing R]
noncomputable section

theorem LateralTheory.EtaleFoundations.shPair_lift {I J : Cx R} (T : TensPre I J) (U : Scheme.{0}) (w : ℤ) :
    (shPair T).lift U w = tS T U w := by sorry
