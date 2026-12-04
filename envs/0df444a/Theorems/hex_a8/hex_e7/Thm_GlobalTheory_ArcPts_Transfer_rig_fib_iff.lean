-- Prove2me | Theorems.hex_a8.hex_e7.Thm_GlobalTheory_ArcPts_Transfer_rig_fib_iff
-- name    : GlobalTheory.ArcPts.Transfer.rig_fib_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:56:38.04816+00:00
-- url     : https://prove2.me/theorems/a8e77bba-401e-5e51-9c27-9d735fdbcc63
-- title:
--   Transfer: rig fib iff
-- statement:
--   The Transfer construction uses the rig fib iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsSecThroughUp.lean#L237-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsSecThroughUp.lean#L237-L249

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
open MonObj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {S S' : Scheme.{0}}
  {t : SAB H S} {t' : SAB H S'} {f : S' ⟶ S} (m : SABMap t' t f) {R : Type} [CommRing R] (y' : Sp R ⟶ S')
variable [IsLocalRing R] {w : LB.Iso t'.PP.L (t.PP.L.pull m.φ)}

theorem GlobalTheory.ArcPts.Transfer.rig_fib_iff (hw : IsRigIso m.cm t'.PP t.PP w)
    {x' : Sp R ⟶ t'.G.left} {x : Sp R ⟶ t.G.left} (hx : x' ≫ m.φ = x) (h₀ : x' = y' ≫ eSec t'.G)
    {τ : t.PP.L.ι → R} {τ' : t'.PP.L.ι → R} (hτ : FrmRel w x' τ τ') :
    (∀ k, ⊤ ≤ x' ⁻¹ᵁ t'.PP.L.U k →
      τ' k = valR y' ((t'.PP.L.pull (eSec t'.G)).U (fun _ => k)) (t'.PP.rig.s (fun _ => k)).val) ↔
    ∀ j, ⊤ ≤ x ⁻¹ᵁ t.PP.L.U j →
      τ j = valR (y' ≫ f) ((t.PP.L.pull (eSec t.G)).U (fun _ => j)) (t.PP.rig.s (fun _ => j)).val := by sorry
