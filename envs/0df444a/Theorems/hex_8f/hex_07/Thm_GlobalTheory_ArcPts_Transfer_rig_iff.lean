-- Prove2me | Theorems.hex_8f.hex_07.Thm_GlobalTheory_ArcPts_Transfer_rig_iff
-- name    : GlobalTheory.ArcPts.Transfer.rig_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:35:07.952975+00:00
-- url     : https://prove2.me/theorems/8f07c483-6027-5131-9867-3b0d8d171fe4
-- title:
--   Transfer: rig iff
-- statement:
--   The Transfer construction uses the rig iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsSecThroughUp.lean#L168-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsSecThroughUp.lean#L168-L190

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

theorem GlobalTheory.ArcPts.Transfer.rig_iff (hL : L.IsLB) (hL' : L'.IsLB) {e' : Y' ⟶ X'} {e : Y ⟶ X} {g : Y' ⟶ Y} (hψ : e' ≫ F = g ≫ e)
    {a : LB.Gen (L'.pull e')} {t : LB.Gen (L.pull e)}
    (H : PMaps w (K := PUnit) (fun _ => e') (fun _ => e) (fun _ => 1) a t g) {y : Sp R ⟶ Y'} (hx : x = y ≫ e')
    {τ : L.ι → R} {τ' : L'.ι → R} (hτ : FrmRel w x τ τ') :
    (∀ k, ⊤ ≤ x ⁻¹ᵁ L'.U k → τ' k = valR y ((L'.pull e').U (fun _ => k)) (a.s (fun _ => k)).val) ↔
      ∀ j, ⊤ ≤ (x ≫ F) ⁻¹ᵁ L.U j → τ j = valR (y ≫ g) ((L.pull e).U (fun _ => j)) (t.s (fun _ => j)).val := by sorry
