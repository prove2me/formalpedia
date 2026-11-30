-- Prove2me | Theorems.hex_66.hex_49.Thm_LateralTheory_E_KernelLocalization_rpull_bd
-- name    : LateralTheory.E.KernelLocalization.rpull_bd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:36:26.548912+00:00
-- url     : https://prove2.me/theorems/6649a69d-b8bd-5829-ad86-4bf293c9dd53
-- title:
--   Kernel Localization: rpull bd
-- statement:
--   The Kernel Localization construction uses the rpull bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KernelLocalization/RangeOfBd.lean#L71-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KernelLocalization/RangeOfBd.lean#L71-L83

import Definitions.hex_85.hex_30.Def_Development_EtaleCohomology_EtaleSheaves_LeafGhostCut
import Definitions.hex_51.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_KernelLocalization_RangeOfBd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC CochainComplex CochainComplex.HomComplex LateralTheory.E.LeafGhostCut
open LateralTheory LateralTheory.E LateralTheory.E.KernelLocalization
variable (R : Type) [CommRing R] (F : Shv R)

theorem LateralTheory.E.KernelLocalization.rpull_bd {U E U' E' : Spc} (f : U ⟶ E) (f' : U' ⟶ E') (u : U' ⟶ U) (e : E' ⟶ E) (comm : f' ≫ e = u ≫ f)
    (m n : ℤ) (h : 1 + m = n) (y : H R U F m) :
    rpull R f f' u e comm F n (bd R F f m n h y) = bd R F f' m n h (pull R u F m y) := by sorry
