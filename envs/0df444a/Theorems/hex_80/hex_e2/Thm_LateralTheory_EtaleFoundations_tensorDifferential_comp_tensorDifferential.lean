-- Prove2me | Theorems.hex_80.hex_e2.Thm_LateralTheory_EtaleFoundations_tensorDifferential_comp_tensorDifferential
-- name    : LateralTheory.EtaleFoundations.tensorDifferential_comp_tensorDifferential
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:36:29.86458+00:00
-- url     : https://prove2.me/theorems/80e2538e-0400-50f3-9ee3-eb337da7b626
-- title:
--   Etale Foundations: tensor Differential comp tensor Differential
-- statement:
--   The Etale Foundations construction uses the tensor Differential comp tensor Differential property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafTensorComplexExists.lean#L77-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafTensorComplexExists.lean#L77-L83

import Definitions.hex_c0.hex_d0.Def_Development_EtaleCohomology_TateTwists_EtaleTensorComplexExistsOfSheafTensorComplex
import Definitions.hex_44.hex_bf.Def_Development_EtaleCohomology_TateTwists_EtaleSheafTensorComplexExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped TensorProduct DirectSum
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations
variable {R : Type} [CommRing R]

theorem LateralTheory.EtaleFoundations.tensorDifferential_comp_tensorDifferential (I J : Cx R) (w : ℤ) : dP I J w ≫ dP I J (w + 1) = 0 := by sorry
