-- Prove2me | Theorems.hex_65.hex_cc.Thm_GlobalTheory_ArcCompare_square_iff
-- name    : GlobalTheory.ArcCompare.square_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:35:21.288156+00:00
-- url     : https://prove2.me/theorems/65cc3e94-2001-5c05-a4d4-46ed030df7df
-- title:
--   Arc Compare: square iff
-- statement:
--   The Arc Compare construction uses the square iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsUniqueH0Section.lean#L92-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsUniqueH0Section.lean#L92-L118

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ArcFramePointTruncation
import Definitions.hex_f6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArc
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_7c.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArcTheta
import Definitions.hex_cf.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LieIdentityArcWitnessIffStatement
import Definitions.hex_0d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ArcWitnessThetaPullbackStatement
import Definitions.hex_cd.hex_01.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsPullQkIffFractionMapStatement
import Definitions.hex_d5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ArcWitnessTangentPointStatement
import Definitions.hex_ba.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ArcWitnessTangentFamilyStatement
import Definitions.hex_72.hex_93.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsUniqueH0Section
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.ArcQ
open GlobalTheory.IndefiniteRowSideFullHecke.SectionsThroughEpsilonPoints hiding Wit WitBC
open GlobalTheory.ConstTan GlobalTheory.FormalPoint ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj MonObj

theorem GlobalTheory.ArcCompare.square_iff {X X₁ X₂ X' : Scheme.{0}} {L : LB X} {L₁ : LB X₁} {L₂ : LB X₂} {L' : LB X'} {F₁ : X₁ ⟶ X}
    {F₂ : X₂ ⟶ X} {G₁ : X' ⟶ X₁} {G₂ : X' ⟶ X₂} (hL : L.IsLB) (hL₁ : L₁.IsLB) (hL' : L'.IsLB)
    (u₁ : LB.Iso L₁ (L.pull F₁)) (v₁ : LB.Iso L' (L₁.pull G₁)) (u₂ : LB.Iso L₂ (L.pull F₂))
    (v₂ : LB.Iso L' (L₂.pull G₂)) (hu : u₁.IsGen) (hv : v₁.IsGen) (e : G₂ ≫ F₂ = G₁ ≫ F₁) :
    (∃ (w₁ : LB.Iso L' (L.pull (G₁ ≫ F₁))) (w₂ : LB.Iso L' (L.pull (G₂ ≫ F₂))),
      HEq w₁ w₂ ∧ Tri u₁ v₁ w₁ ∧ Tri u₂ v₂ w₂) ↔
    ∀ (Z : Scheme.{0}) (f : Z ⟶ X') (z : Z) (j : L.ι) (i : L₁.ι) (i' : L₂.ι) (k : L'.ι), (f ≫ G₁ ≫ F₁) z ∈ L.U j →
      (f ≫ G₁) z ∈ L₁.U i → (f ≫ G₂) z ∈ L₂.U i' → f z ∈ L'.U k →
      gw u₁ (f ≫ G₁) z j i * gw v₁ f z i k = gw u₂ (f ≫ G₂) z j i' * gw v₂ f z i' k := by sorry
