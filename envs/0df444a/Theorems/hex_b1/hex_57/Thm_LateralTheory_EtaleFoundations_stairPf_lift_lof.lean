-- Prove2me | Theorems.hex_b1.hex_57.Thm_LateralTheory_EtaleFoundations_stairPf_lift_lof
-- name    : LateralTheory.EtaleFoundations.stairPf.lift_lof
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:31:48.995366+00:00
-- url     : https://prove2.me/theorems/b1575022-88a3-441a-859e-f0f352dff967
-- title:
--   stair Pf: lift lof
-- statement:
--   The stair Pf construction uses the lift lof property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TensorVanishing/TensZero.lean#L83-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TensorVanishing/TensZero.lean#L83-L89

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

theorem LateralTheory.EtaleFoundations.stairPf.lift_lof (τ : Pair C J T) (U : Scheme.{0}) (w : ℤ) (p : Ix w) (a : Sec (C.X p.1.1) U)
    (b : Sec (J.X p.1.2) U) :
    τ.lift U w (DirectSum.lof (ULift.{1} R) (Ix w) (Cmp C J U w) p (a ⊗ₜ b)) = τ.mul U p.1.1 p.1.2 w p.2 a b := by sorry
