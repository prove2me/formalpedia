-- Prove2me | Theorems.hex_87.hex_2c.Thm_GlobalTheory_ThetaExtend_exists_frame_up
-- name    : GlobalTheory.ThetaExtend.exists_frame_up
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:42:08.234744+00:00
-- url     : https://prove2.me/theorems/872cc274-d64a-5810-b8ac-6fbbfc7df697
-- title:
--   Theta Extend: exists frame up
-- statement:
--   The Theta Extend construction uses the exists frame up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsoThrough.lean#L188-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsoThrough.lean#L188-L278

import Mathlib
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSystemOfPolarisedLevel
import Definitions.hex_05.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniversalBasisMoveBaseChange
import Definitions.hex_ae.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsTorsFrameOfSymLift
import Definitions.hex_e2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UtestGeomNonempty
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFramesOnUniformisedFibreThroughIso
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_7f.hex_70.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ExistsGeneratorOfIsField
import Definitions.hex_8c.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GtPtsVal
import Definitions.hex_c9.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoThrough
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ThetaExtend
open GlobalTheory.ThetaPtMove GlobalTheory.CommPairing GlobalTheory.ConstFam GlobalTheory.GlobalLift
open FrameMove

theorem GlobalTheory.ThetaExtend.exists_frame_up (hLaw : Laws) {S S₀ : Scheme.{0}} [IsLocallyNoetherian S] {T : Over S} {T₀ : Over S₀}
    [IsIntegral T.left] [GlobalTheory.IsNormalScheme T.left] [Subsingleton T₀.left] {f : S₀ ⟶ S} {h : T₀.left ⟶ T.left}
    (y : T₀.left) (hg : ∀ V : T.left.Opens, (V : Set T.left).Nonempty → h y ∈ V)
    (hf : ∀ t : T₀.left.presheaf.stalk y, ∃ a b : Γ(T.left, ⊤), b ≠ 0 ∧ t * gs h y ⊤ b = gs h y ⊤ a)
    [IsDomain (T₀.left.presheaf.stalk y)] {P : PolAV S} {P₀ : PolAV S₀} {φ : P₀.A.left ⟶ P.A.left}
    (gp : IsGrpPullback P₀.A P.A f φ) {w : LB.Iso P₀.L (P.L.pull φ)} (hw : w.IsGen)
    {rig : LB.Gen (P.L.pull (eSec P.A))} {rig₀ : LB.Gen (P₀.L.pull (eSec P₀.A))} (hrig : rig.IsGen)
    (hr : GenThrough w (fun _ : PUnit => eSec P₀.A) (fun _ : PUnit => eSec P.A) (fun _ => 1) rig₀ rig f)
    {x : T ⟶ P.A} {x₀ : T₀ ⟶ P₀.A} (hx : x₀.left ≫ φ = h ≫ x.left) {n : ℕ} (hn : n ≠ 0)
    (hxn : x ^ n = 1) {τ₀} (H : IsTorsFrame P₀ rig₀ n x₀ τ₀) :
    ∃ τ, IsTorsFrame P rig n x τ ∧
      GenThrough w (fun _ : Fin 1 => x₀.left) (fun _ : Fin 1 => x.left) (fun _ => 1) τ₀ τ h := by sorry
