-- Prove2me | Theorems.hex_d1.hex_07.Thm_GlobalTheory_PullLinear_exists_point
-- name    : GlobalTheory.PullLinear.exists_point
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T07:15:27.131559+00:00
-- url     : https://prove2.me/theorems/d1071c46-c254-43a2-9062-9b7d413c7dea
-- title:
--   Pull Linear: exists point
-- statement:
--   The Pull Linear construction uses the exists point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/IsLinearOfIsPullUniformisation.lean#L131-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/IsLinearOfIsPullUniformisation.lean#L131-L147

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_0c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValTorusPointAndTranslate
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GmMulEqOfResMulEq
import Definitions.hex_b0.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsLinearOfIsPullUniformisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PullLinear
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TorusCoord
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {I : Ideal R}
  {I' : Ideal R'} {D : DegPre R} {D' : DegPre R'} {e : ℕ}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
  {G' : Over (Spec (CommRingCat.of R'))} [GrpObj G'] [IsCommMonObj G']
  (g : GtCoord I D e G) (g' : GtCoord I' D' e G') {F : D'.P.A.left ⟶ D.P.A.left}
  {h : (thickObj R' I' e G').left ⟶ (thickObj R I e G).left}

theorem GlobalTheory.PullLinear.exists_point {x' : D'.X} {x : D.X} (hp : g'.pG.left ≫ F = h ≫ g.pG.left)
    (hψ : ∀ κ : Fin 4, D'.Oφ g'.pG x' κ ≫ F = h ≫ D.Oφ g.pG x κ)
    {Z' : Over (Spec (CommRingCat.of (R' ⧸ I' ^ (e + 1))))} (τ' : Z' ⟶ WeightPf.Te D' I' e) :
    ∃ (s : Z'.left ⟶ Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))) (τ : Over.mk s ⟶ WeightPf.Te D I e),
      (τ ≫ g.i).left = (τ' ≫ g'.i).left ≫ h := by sorry
