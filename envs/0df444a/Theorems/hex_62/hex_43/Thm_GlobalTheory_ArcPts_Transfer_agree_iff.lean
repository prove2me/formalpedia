-- Prove2me | Theorems.hex_62.hex_43.Thm_GlobalTheory_ArcPts_Transfer_agree_iff
-- name    : GlobalTheory.ArcPts.Transfer.agree_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:56:32.344345+00:00
-- url     : https://prove2.me/theorems/62436aa9-3a5c-5389-a5fe-d01d66a11cd4
-- title:
--   Transfer: agree iff
-- statement:
--   The Transfer construction uses the agree iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsSecThroughUp.lean#L130-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsSecThroughUp.lean#L130-L144

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_98.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSecThroughUp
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
open GlobalTheory GlobalTheory.ArcPts GlobalTheory.ArcPts.Transfer
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts GlobalTheory.ConstFam GlobalTheory.FormalValue
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {R : Type} [CommRing R] [IsLocalRing R]
variable {w : LB.Iso L' (L.pull F)} {x : Sp R ⟶ X'}

theorem GlobalTheory.ArcPts.Transfer.agree_iff (hL : L.IsLB) (hL' : L'.IsLB) {n : ℕ} {τ a : L.ι → R} {τ' a' : L'.ι → R} {r : R}
    (H : FrmRel w x τ τ') (H' : ∀ j k, F (x (cpt R)) ∈ L.U j → x (cpt R) ∈ L'.U k → a j = wv w x j k ^ n * a' k) :
    (∀ k, ⊤ ≤ x ⁻¹ᵁ L'.U k → a' k = r * τ' k ^ n) ↔ ∀ j, ⊤ ≤ (x ≫ F) ⁻¹ᵁ L.U j → a j = r * τ j ^ n := by sorry
