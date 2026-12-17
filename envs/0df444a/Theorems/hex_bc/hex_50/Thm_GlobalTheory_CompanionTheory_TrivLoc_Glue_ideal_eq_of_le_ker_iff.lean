-- Prove2me | Theorems.hex_bc.hex_50.Thm_GlobalTheory_CompanionTheory_TrivLoc_Glue_ideal_eq_of_le_ker_iff
-- name    : GlobalTheory.CompanionTheory.TrivLoc.Glue.ideal_eq_of_le_ker_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:33:40.578217+00:00
-- url     : https://prove2.me/theorems/bc50d280-aa8e-545d-a8fa-9f7a5b781752
-- title:
--   Glue: ideal eq of le ker iff
-- statement:
--   The Glue construction uses the ideal eq of le ker iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AffineIdealLocusCriterion.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AffineIdealLocusCriterion.lean#L11-L18

import Mathlib
import Definitions.hex_aa.hex_13.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_LeftZeroDuality_H1StructureDimLe
import Definitions.hex_7c.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPowMulOfAway
import Definitions.hex_24.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineIdealLocusCriterion
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual PositivityTheory.ObstructionTrivialLocus GlobalTheory.CompanionTheory.TrivLoc
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TrivLoc GlobalTheory.CompanionTheory.TrivLoc.Glue

theorem GlobalTheory.CompanionTheory.TrivLoc.Glue.ideal_eq_of_le_ker_iff {A : Type} [CommRing A] {I J : Ideal A}
    (h : ∀ (R : Type) [CommRing R] (g : A →+* R), I ≤ RingHom.ker g ↔ J ≤ RingHom.ker g) :
    I = J := by sorry
