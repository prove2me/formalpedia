-- Prove2me | Theorems.hex_bd.hex_b8.Thm_GlobalTheory_FibrePull_TransportedAlt_hasVal_iff
-- name    : GlobalTheory.FibrePull.TransportedAlt.hasVal_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:20:17.495348+00:00
-- url     : https://prove2.me/theorems/bdb8b892-92d7-5beb-b2cd-1ed4fd795973
-- title:
--   Transported Alt: has Val iff
-- statement:
--   The Transported Alt construction uses the has Val iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsFptsPull.lean#L93-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsFptsPull.lean#L93-L108

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFptsPull
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.FibrePull
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {A : Type} [CommRing A] [IsLocalRing A]
variable {w : LB.Iso L' (L.pull F)} {p' : Y' ⟶ X'} {p : Y ⟶ X} {h : Y' ⟶ Y} {n : ℕ}

theorem GlobalTheory.FibrePull.TransportedAlt.hasVal_iff (hL : L.IsLB) (hL' : L'.IsLB) (hp : p' ≫ F = h ≫ p) {a : SecP L' p' n} {t : SecP L p n}
    (H : TransportedAlt w a t h) (r : Sp A ⟶ Y') {τ : L.ι → A} {τ' : L'.ι → A}
    (hτ : ∀ j k, ⊤ ≤ ((r ≫ p') ≫ F) ⁻¹ᵁ L.U j → ⊤ ≤ (r ≫ p') ⁻¹ᵁ L'.U k → τ j = wv w (r ≫ p') j k * τ' k) (c : A) :
    HasVal a r τ' c ↔ HasVal t (r ≫ h) τ c := by sorry
