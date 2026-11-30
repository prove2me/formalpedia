-- Prove2me | Theorems.hex_7d.hex_36.Thm_LateralTheory_EtaleFoundations_FlipPf_isTensor_flip
-- name    : LateralTheory.EtaleFoundations.FlipPf.isTensor_flip
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:22:02.315479+00:00
-- url     : https://prove2.me/theorems/7d364a87-5c1e-502d-82cb-7a5d344e43d9
-- title:
--   Flip Pf: is Tensor flip
-- statement:
--   The Flip Pf construction uses the is Tensor flip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/IsTensorFlip.lean#L105-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/IsTensorFlip.lean#L105-L119

import Definitions.hex_db.hex_67.Def_Development_EtaleCohomology_TateTwists_EtaleComplexPairingFlipExists
import Definitions.hex_4e.hex_33.Def_Development_EtaleCohomology_TateTwists_IsTensorFlip
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open scoped DirectSum TensorProduct
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.FlipPf
open GlobalTheory.EtC
variable {R : Type} [CommRing R]

theorem LateralTheory.EtaleFoundations.FlipPf.isTensor_flip {I J K : Cx R} (μ : Pair I J K) (hμ : μ.IsTensor) : (flipPair μ).IsTensor := by sorry
