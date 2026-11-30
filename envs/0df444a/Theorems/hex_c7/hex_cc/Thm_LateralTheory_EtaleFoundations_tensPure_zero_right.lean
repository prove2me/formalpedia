-- Prove2me | Theorems.hex_c7.hex_cc.Thm_LateralTheory_EtaleFoundations_tensPure_zero_right
-- name    : LateralTheory.EtaleFoundations.tensPure_zero_right
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:36:30.59693+00:00
-- url     : https://prove2.me/theorems/c7ccf7af-d846-5b13-9a93-9d886d614450
-- title:
--   Etale Foundations: tens Pure zero right
-- statement:
--   The Etale Foundations construction uses the tens Pure zero right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafTensorComplexExists.lean#L74-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafTensorComplexExists.lean#L74-L75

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

theorem LateralTheory.EtaleFoundations.tensPure_zero_right (I J : Cx R) {U : Scheme.{0}} (s t w : ℤ) (h : s + t = w) (a : Sec (I.X s) U) :
    tensPure (J := J) s t w h a 0 = 0 := by sorry
