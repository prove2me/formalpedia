-- Prove2me | Theorems.hex_b3.hex_44.Thm_LateralTheory_EtaleFoundations_stairPf_loc_all
-- name    : LateralTheory.EtaleFoundations.stairPf.loc_all
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:31:06.009359+00:00
-- url     : https://prove2.me/theorems/b3446434-fa77-5f64-bf0b-b164a77fefb6
-- title:
--   stair Pf: loc all
-- statement:
--   The stair Pf construction uses the loc all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TensorVanishing/TensZero.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TensorVanishing/TensZero.lean#L14-L15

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

theorem LateralTheory.EtaleFoundations.stairPf.loc_all {U : Scheme.{0}} {P : ∀ V : Scheme.{0}, (V ⟶ U) → Prop} (h : ∀ V g, P V g) : Loc U P := by sorry
