-- Prove2me | Theorems.hex_d1.hex_ea.Thm_LateralTheory_EtaleFoundations_stairPf_lift_res
-- name    : LateralTheory.EtaleFoundations.stairPf.lift_res
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:31:43.428356+00:00
-- url     : https://prove2.me/theorems/d1ea9e27-db31-4d6a-90e3-f7327b1968a5
-- title:
--   stair Pf: lift res
-- statement:
--   The stair Pf construction uses the lift res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TensorVanishing/TensZero.lean#L103-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TensorVanishing/TensZero.lean#L103-L112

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
variable {C J T : Cx R}

theorem LateralTheory.EtaleFoundations.stairPf.lift_res (τ : Pair C J T) {V U : Scheme.{0}} (g : V ⟶ U) (w : ℤ) (x : Tens C J U w) :
    τ.lift V w (Tens.res g w x) = Sec.res g (τ.lift U w x) := by sorry
