-- Prove2me | Theorems.hex_d5.hex_6d.Thm_GlobalTheory_ProjSpace_toProj_secPull_coord
-- name    : GlobalTheory.ProjSpace.toProj_secPull_coord
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:34:46.087507+00:00
-- url     : https://prove2.me/theorems/d56d4c35-59c1-4300-a056-a2862b22e002
-- title:
--   Proj Space: to Proj sec Pull coord
-- statement:
--   The Proj Space construction uses the to Proj sec Pull coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsProjOverMorphismRestrictOfRelAmple.lean#L357-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsProjOverMorphismRestrictOfRelAmple.lean#L357-L360

import Mathlib
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Theorems.hex_77.hex_d2.Thm_GlobalTheory_ProjSpace_iSup_nonzeroLocus_coord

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

theorem GlobalTheory.ProjSpace.toProj_secPull_coord (φ : Y ⟶ PSpace R M) :
    toProj (φ ≫ PSpace.str R M) (fun i => secPull (coord R M i) φ)
      (iSup_nonzeroLocus_secPull (iSup_nonzeroLocus_coord R M) φ) = φ := by sorry
