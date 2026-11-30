-- Prove2me | Theorems.hex_9b.hex_8b.Thm_GlobalTheory_ProjSpace_veryAmpleAt_iff
-- name    : GlobalTheory.ProjSpace.veryAmpleAt_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:24:47.642485+00:00
-- url     : https://prove2.me/theorems/9b8b88b0-e526-5758-bfcd-955a5c60da11
-- title:
--   Proj Space: very Ample At iff
-- statement:
--   The Proj Space construction uses the very Ample At iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsProjOverMorphismRestrictOfRelAmple.lean#L456-L461
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsProjOverMorphismRestrictOfRelAmple.lean#L456-L461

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
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.ProjSpace.veryAmpleAt_iff {S : Scheme.{0}} (A : Over S) [GrpObj A] (B : LB A.left) (N : ℕ) :
    VeryAmpleAt A B N ↔ ∀ (U : S.Opens) (hU : IsAffineOpen U), ∃ (M : ℕ)
      (s : Fin (M + 1) → (powOver A B U N).Sec) (hs : ⨆ i, nonzeroLocus (s i) = ⊤),
      IsClosedImmersion (toProj (R := Γ(S, U)) (A.hom ∣_ U ≫ hU.isoSpec.hom) s hs) := by sorry
