-- Prove2me | Theorems.hex_a6.hex_46.Thm_GlobalTheory_AutFin_acts_of_cancel
-- name    : GlobalTheory.AutFin.acts_of_cancel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:26:05.187601+00:00
-- url     : https://prove2.me/theorems/a64627bb-b57b-5032-ba54-f8fb6300b5b6
-- title:
--   Aut Fin: acts of cancel
-- statement:
--   The Aut Fin construction uses the acts of cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ThetaGeneratorEqRootOfUnityMul.lean#L295-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ThetaGeneratorEqRootOfUnityMul.lean#L295-L317

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9f.hex_a6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabMapCubical
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_d1.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThetaFramePf
import Definitions.hex_a6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqOfDominantGeometricPointsOfUnramified
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_ef.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolAVPullbackOfIsLocalRing
import Definitions.hex_2a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaGeneratorEqRootOfUnityMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AutFin
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {S : Type} [CommRing S] {x : Sp S ⟶ Xo.X}
  {t' : SAB H (Sp S)}

theorem GlobalTheory.AutFin.acts_of_cancel {A G B Y : Scheme.{0}} {L : LB A} {M : LB G} (hL : L.IsLB) (hM : M.IsLB) {p : A ⟶ Sp S}
    {e : Sp S ⟶ A} {rig : LB.Gen (L.pull e)} {e₀ : B ⟶ G} {rig₀ : LB.Gen (M.pull e₀)} {b b' : Sp S ⟶ B} (hb : b' = b)
    {φ φ' : A ⟶ G} {θ : A ⟶ A} (hθ : θ ≫ φ = φ') (he : e ≫ θ = e)
    {w : LB.Iso L (M.pull φ)} {w' : LB.Iso L (M.pull φ')} (hw : PGen w) (hw' : PGen w')
    (r₁ : PMaps w (K := PUnit) (fun _ => e) (fun _ => e₀) (fun _ => 1) rig rig₀ b)
    (r₂ : PMaps w' (K := PUnit) (fun _ => e) (fun _ => e₀) (fun _ => 1) rig rig₀ b')
    {σ σ' : LB.Sec L} {ζ : S} (hζ : ∀ i, σ'.f i = constFn p _ ζ * σ.f i) {g : A ⟶ Y} {V : M.ι → Y.Opens}
    {s : ∀ j, Γ(Y, V j)}
    (K : ∀ (Z : Scheme.{0}) (r : Z ⟶ A) (z : Z) (j : M.ι) (k : L.ι), φ (r z) ∈ M.U j → r z ∈ L.U k →
      gs (r ≫ g) z (V j) (s j) = (gw w r z j k).val * gs r z _ (σ.f k))
    (K' : ∀ (Z : Scheme.{0}) (r : Z ⟶ A) (z : Z) (j : M.ι) (k : L.ι), φ' (r z) ∈ M.U j → r z ∈ L.U k →
      gs (r ≫ θ ≫ g) z (V j) (s j) = (gw w' r z j k).val * gs r z _ (σ'.f k)) :
    Acts p e rig σ θ ζ := by sorry
