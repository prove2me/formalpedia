-- Prove2me | Theorems.hex_d1.hex_95.Thm_GlobalTheory_UPoinc_LocSpread_exists_affine_subset
-- name    : GlobalTheory.UPoinc.LocSpread.exists_affine_subset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:31:05.335486+00:00
-- url     : https://prove2.me/theorems/d195edf5-0f5c-5401-ae3d-a184e53b4508
-- title:
--   Loc Spread: exists affine subset
-- statement:
--   The Loc Spread construction uses the exists affine subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitIntCastStalkIff.lean#L185-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitIntCastStalkIff.lean#L185-L191

import Mathlib
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Definitions.hex_a8.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitIntCastStalkIff
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.LocSpread
set_option backward.isDefEq.respectTransparency false
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω} {w : M.Z}

theorem GlobalTheory.UPoinc.LocSpread.exists_affine_subset {V : M.Z.Opens} (hwV : w ∈ V) {s : Set Ω} (hs : s.Finite) (h : s ⊆ M.O w) :
    ∃ U : M.Z.Opens, U ≤ V ∧ IsAffineOpen U ∧ w ∈ U ∧ s ⊆ M.ringOn U := by sorry
