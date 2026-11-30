-- Prove2me | Theorems.hex_9e.hex_d1.Thm_GlobalTheory_ProjSpace_veryAmpleBy_comp_iff
-- name    : GlobalTheory.ProjSpace.veryAmpleBy_comp_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:31:41.511662+00:00
-- url     : https://prove2.me/theorems/9ed12b89-c58d-4237-adbd-845f3ae05be9
-- title:
--   Proj Space: very Ample By comp iff
-- statement:
--   The Proj Space construction uses the very Ample By comp iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsProjOverMorphismRestrictOfRelAmple.lean#L418-L439
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsProjOverMorphismRestrictOfRelAmple.lean#L418-L439

import Mathlib
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi (LB res pullU)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus PolAV RelAmple VeryAmpleAt powOver)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG LBIso IsProjOver)
open ReciprocityTheory.ChartRestriction.G.DVR.SecOps (secScale)
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.AbLaw
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ProjSpace
variable {R : Type} [CommRing R] {M : ℕ} {Y Z : Scheme.{0}} {L L' : LB Y}

theorem GlobalTheory.ProjSpace.veryAmpleBy_comp_iff {T : Scheme.{0}} (q : Y ⟶ T) (e : T ⟶ Sp R) [IsIso e] (s : Fin (M + 1) → L.Sec) :
    VeryAmpleBy (q ≫ e) L s ↔
      (⨆ i, nonzeroLocus (s i) = ⊤) ∧ ∀ i, IsAffineOpen (nonzeroLocus (s i)) ∧
        ∃ r : Fin (M + 1) → Γ(Y, nonzeroLocus (s i)),
          (∀ j k, resG _ (inf_le_right : nonzeroLocus (s i) ⊓ L.U k ≤ L.U k) ((s j).f k) =
            resG _ inf_le_left (r j) * resG _ inf_le_right ((s i).f k)) ∧
          Function.Surjective (eval₂Hom (q.appLE ⊤ (nonzeroLocus (s i)) le_top).hom r) := by sorry
