-- Prove2me | Theorems.hex_c1.hex_59.Thm_LateralTheory_EtaleFoundations_shPair_isTensor
-- name    : LateralTheory.EtaleFoundations.shPair_isTensor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:30:03.804382+00:00
-- url     : https://prove2.me/theorems/c159367b-a6df-5851-9149-1c385b40006e
-- title:
--   Etale Foundations: sh Pair is Tensor
-- statement:
--   The Etale Foundations construction uses the sh Pair is Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TtTensExPfSh.lean#L55-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TtTensExPfSh.lean#L55-L71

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

theorem LateralTheory.EtaleFoundations.shPair_isTensor {I J : Cx R} (T : TensPre I J) : (shPair T).IsTensor := by sorry
