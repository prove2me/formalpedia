-- Prove2me | Theorems.hex_cb.hex_b9.Thm_GlobalTheory_ZJ_FibreCoord_exists_local_generators
-- name    : GlobalTheory.ZJ.FibreCoord.exists_local_generators
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:33:30.411131+00:00
-- url     : https://prove2.me/theorems/cbb9ed63-027b-543c-8490-6596a5978ddb
-- title:
--   Fibre Coord: exists local generators
-- statement:
--   The Fibre Coord construction uses the exists local generators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsCoordReducedFibreClosedPoint.lean#L17-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsCoordReducedFibreClosedPoint.lean#L17-L58

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_8d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FinrankOfIsStandardSmoothOfRelativeDimension
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_b7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemPadicAlgClValuationSubringIffNormLeOne
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_JacobsonClosedPointsToolsInt
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_1f.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLocalCoordinates
import Definitions.hex_e9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KbIsAlgClosedAndConj
import Definitions.hex_a8.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCoordReducedFibreClosedPoint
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.FibreCoord

theorem GlobalTheory.ZJ.FibreCoord.exists_local_generators {K B : Type} [Field K] [CommRing B] [Algebra K B] {g : ℕ}
    (h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension g) (algebraMap K B)) (χ : B →ₐ[K] K) :
    ∃ (t : Fin g → B) (s : B), χ s ≠ 0 ∧ (∀ i, χ (t i) = 0) ∧
      ∀ b, χ b = 0 → s * b ∈ Ideal.span (Set.range t) := by sorry
