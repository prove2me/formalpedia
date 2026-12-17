-- Prove2me | Theorems.hex_58.hex_db.Thm_GlobalTheory_UPoinc_LocSpread_exists_model
-- name    : GlobalTheory.UPoinc.LocSpread.exists_model
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:38:59.080376+00:00
-- url     : https://prove2.me/theorems/58db7632-8aa4-5aed-b544-2c8d05eada93
-- title:
--   Loc Spread: exists model
-- statement:
--   The Loc Spread construction uses the exists model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitIntCastStalkIff.lean#L314-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitIntCastStalkIff.lean#L314-L328

import Mathlib
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Definitions.hex_a8.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitIntCastStalkIff
import Theorems.hex_4b.hex_99.Thm_GlobalTheory_GtDescent_exists_model
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_88.hex_b4.Thm_GlobalTheory_Published_ToroidalChartsForFan_exists_model
import Theorems.hex_33.hex_f5.Thm_GlobalTheory_Published_ToroidalCharts_exists_model
import Theorems.hex_c3.hex_25.Thm_GlobalTheory_SS_CompatCrit_exists_model
import Theorems.hex_b9.hex_ba.Thm_GlobalTheory_ThetaCrit_exists_model
import Theorems.hex_d7.hex_08.Thm_GlobalTheory_TorusModel_exists_model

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Geo.Tor.Level H}

theorem GlobalTheory.UPoinc.LocSpread.exists_model {Xo : Moduli D l} {c : Coeff l} (hc : ∀ n : ℤ, n ≠ 0 → IsUnit (n : M.O w)) {V : M.Z.Opens}
    (hw : w ∈ V) (u : Sp (ratHull (M.ringOn V)) ⟶ Xo.XF c) :
    ∃ (U : M.Z.Opens) (h : M.ringOn V ≤ M.ringOn U) (P : PolAV (Sp (M.ringOn U))), U ≤ V ∧ IsAffineOpen U ∧ w ∈ U ∧
      UOver Xo c P (toRat (M.ringOn U)) (spMap (Subalgebra.inclusion (ratHull_mono h)).toRingHom ≫ u) := by sorry
