-- Prove2me | Theorems.hex_5b.hex_9e.Thm_GlobalTheory_GenericPoints_exists_genPts
-- name    : GlobalTheory.GenericPoints.exists_genPts
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:44:43.112683+00:00
-- url     : https://prove2.me/theorems/5b9ef672-b174-5824-8f91-739ce67f7e54
-- title:
--   Generic Points: exists gen Pts
-- statement:
--   The Generic Points construction uses the exists gen Pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsChartLoc.lean#L180-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsChartLoc.lean#L180-L278

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
import Definitions.hex_e5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsChartLoc
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add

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
open GlobalTheory GlobalTheory.GenericPoints
open GlobalTheory.FieldBaseChange GlobalTheory.Points GlobalTheory.TuplePoint
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)]

theorem GlobalTheory.GenericPoints.exists_genPts (A : AnArc (𝓞 E)) (t : SAB H (Sp ℂ⟦X⟧)) (L : RigLB t.G) (hb : L = t.PP)
    (x : A.V → (Over.mk (spMap (algebraMap ℂ⟦X⟧ ℂ⟦X⟧)) ⟶ t.G)) (τ : A.V → L.L.ι → ℂ⟦X⟧)
    (add : ∀ v v', x (v + v') = x v * x v') (lin : ∀ (e : 𝓞 E) v, x (A.actV e v) = x v ≫ t.act.act e)
    (frm : ∀ v, IsFrm L.L (x v).left (τ v))
    (rig : ∀ j, ⊤ ≤ (x 0).left ⁻¹ᵁ L.L.U j →
      τ 0 j = valR (𝟙 (Sp ℂ⟦X⟧)) ((L.L.pull (eSec t.G)).U (fun _ => j)) (L.rig.s (fun _ => j)).val)
    (sig : ∀ (j : ℕ) [NeZero j] (α : A.X), ∀ th ∈ A.Theta j α, ∃ (m : ℕ) (σ : Out.H0 L.L j),
      ValsAt (fun v => (x v).left) τ σ (fun v => HahnSeries.single (m : ℤ) (1 : ℂ) * A.FSum j α th v))
    (span : ∀ (j : ℕ) [NeZero j] (σ : Out.H0 L.L j), ∃ f, IsComb A j Set.univ f ∧
      ValsAt (fun v => (x v).left) τ σ f ∧ ((∀ v, f v = 0) → ∀ i, σ.f i = 0))
    (clear : ∀ k : ℕ, 1 ≤ k → ∀ s, ∃ (r : ℂ⟦X⟧) (σ : Out.H0 L.L k), r ≠ 0 ∧
      resGen (K := ℂ⸨X⸩) t.G L.L k σ = algebraMap ℂ⟦X⟧ ℂ⸨X⸩ r • s) :
    ∃ Φ : GenPts A t (spMap (algebraMap ℂ⟦X⟧ ℂ⸨X⸩)), ∀ v,
      (Φ.x v).left = spMap (algebraMap ℂ⟦X⟧ ℂ⸨X⸩) ≫ (x v).left ∧ ∀ (jL : L.L.ι) (j : t.PP.L.ι), HEq jL j →
        ⊤ ≤ (x v).left ⁻¹ᵁ L.L.U jL → Φ.τ v j = (algebraMap ℂ⟦X⟧ ℂ⸨X⸩) (τ v jL) := by sorry
