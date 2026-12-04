-- Prove2me | Theorems.hex_a2.hex_8a.Thm_GlobalTheory_LevelCover_good_push_iff
-- name    : GlobalTheory.LevelCover.good_push_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:45:23.994117+00:00
-- url     : https://prove2.me/theorems/a28ae192-c7ab-52bc-a4d9-4c2050750068
-- title:
--   Level Cover: good push iff
-- statement:
--   The Level Cover construction uses the good push iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsFiniteEtaleLevelCoverOfPowEqOne.lean#L145-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsFiniteEtaleLevelCoverOfPowEqOne.lean#L145-L169

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_4f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveRestrictPointsOfEtaleOfHenselian
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_42.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenWeilIsIff
import Definitions.hex_54.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelStructureOfWeilPairing
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleSymmetryHypothesisBaseChange
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLevelCoverOfPowEqOne
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.LevelCover
variable {S : Scheme.{0}}

theorem GlobalTheory.LevelCover.good_push_iff {S' : Scheme.{0}} (P : Out.PolAV S) (g N' : ℕ) (c : Γ(S, ⊤)ˣ)
    (Q : Fin (2 * g) → (Out.baseOver S ⟶ P.A)) {G' : Over S'} [GrpObj G'] {f : S' ⟶ S} {φ : G'.left ⟶ P.A.left}
    (h : IsGrpPullback G' P.A f φ) {L' : LB G'.left} (hL' : L'.IsLB) (hb : LBIso L' (P.L.pull φ))
    (pt : Fin (2 * g) → (Out.baseOver S' ⟶ G')) :
    Good P g N' c Q (Over.mk ((Out.baseOver S').hom ≫ f)) (fun i => pushPt h.1.w (pt i)) ↔
      (∀ i, pt i ^ (N' ^ 2) = 1) ∧ (∀ i, (pt i ^ N').left ≫ φ = f ≫ (Q i).left) ∧
        ∀ i j, Out.WeilIs G' L' (N' ^ 2 : ℕ) (pt i) (pt j)
          (Units.map f.appTop.hom.toMonoidHom c ^ Out.stdSymp g i j) := by sorry
