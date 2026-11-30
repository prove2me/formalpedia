-- Prove2me | Theorems.hex_ca.hex_9b.Thm_P2M_LateralTheory_EtaleFoundations_stairPf_tens_zero__abc461997c52
-- name    : P2M_LateralTheory_EtaleFoundations_stairPf_tens_zero__abc461997c52
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:55:32.49364+00:00
-- url     : https://prove2.me/theorems/ca9bd9a3-3a88-5521-9847-8cf7aa9064ad
-- title:
--   P2 M Lateral Theory Etale Foundations stair Pf tens zero  abc461997c52: P2 M Lateral Theory Etale Foundations stair Pf tens zero  abc461997c52
-- statement:
--   The P2 M Lateral Theory Etale Foundations stair Pf tens zero  abc461997c52 construction uses the P2 M Lateral Theory Etale Foundations stair Pf tens zero  abc461997c52 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TensorVanishing.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TensorVanishing.lean#L10-L15

import Definitions.hex_fd.hex_a2.Def_Development_EtaleCohomology_TateTwists_TensorVanishing_TensZero
import Definitions.hex_3a.hex_a4.Def_Development_EtaleCohomology_TateTwists_TensorVanishing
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
variable {R : Type} [CommRing R] {C J T : Cx R}

theorem P2M_LateralTheory_EtaleFoundations_stairPf_tens_zero__abc461997c52 {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module (ULift.{1} R) M]
    [Module (ULift.{1} R) N] (hN : ∀ m : N, m = 0) (x : M ⊗[ULift.{1} R] N) : x = 0 := by sorry

alias «LateralTheory».«EtaleFoundations».«stairPf».«tens_zero'» := P2M_LateralTheory_EtaleFoundations_stairPf_tens_zero__abc461997c52
