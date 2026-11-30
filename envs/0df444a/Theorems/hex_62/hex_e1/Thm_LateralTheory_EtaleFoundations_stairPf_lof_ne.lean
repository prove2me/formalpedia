-- Prove2me | Theorems.hex_62.hex_e1.Thm_LateralTheory_EtaleFoundations_stairPf_lof_ne
-- name    : LateralTheory.EtaleFoundations.stairPf.lof_ne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:55:33.819956+00:00
-- url     : https://prove2.me/theorems/62e1685f-a9aa-5d1b-9acc-303c8151103e
-- title:
--   stair Pf: lof ne
-- statement:
--   The stair Pf construction uses the lof ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TensorVanishing.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TensorVanishing.lean#L45-L49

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

theorem LateralTheory.EtaleFoundations.stairPf.lof_ne (U : Scheme.{0}) (n : ℤ) (i j : Ix n) (h : i.1.2 ≠ j.1.2) (v : Cmp C J U n i) :
    (DirectSum.lof (ULift.{1} R) (Ix n) (Cmp C J U n) i v) j = 0 := by sorry
