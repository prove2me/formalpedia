-- Prove2me | Theorems.hex_cb.hex_cc.Thm_LateralTheory_EtaleFoundations_stairPf_tens_zero
-- name    : LateralTheory.EtaleFoundations.stairPf.tens_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:30:58.54015+00:00
-- url     : https://prove2.me/theorems/cbcce851-cb24-5110-aa9a-c6abe5156511
-- title:
--   stair Pf: tens zero
-- statement:
--   The stair Pf construction uses the tens zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TensorVanishing/TensZero.lean#L48-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TensorVanishing/TensZero.lean#L48-L53

import Definitions.hex_20.hex_55.Def_Development_EtaleCohomology_TateTwists_acycPf
import Definitions.hex_fd.hex_a2.Def_Development_EtaleCohomology_TateTwists_TensorVanishing_TensZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open scoped TensorProduct DirectSum
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.stairPf
variable {R : Type} [CommRing R]

theorem LateralTheory.EtaleFoundations.stairPf.tens_zero {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module (ULift.{1} R) M]
    [Module (ULift.{1} R) N] (hM : ∀ m : M, m = 0) (x : M ⊗[ULift.{1} R] N) : x = 0 := by sorry
