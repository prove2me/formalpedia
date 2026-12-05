-- Prove2me | Theorems.hex_cd.hex_56.Thm_GlobalTheory_T_powerBasisCoords_isTorusHermitianIsometry
-- name    : GlobalTheory.T.powerBasisCoords_isTorusHermitianIsometry
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:36:50.906043+00:00
-- url     : https://prove2.me/theorems/cd5654c4-eaf3-5a34-a5e6-78efdc92e065
-- title:
--   T: power Basis Coords is Torus Hermitian Isometry
-- statement:
--   The T construction uses the power Basis Coords is Torus Hermitian Isometry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PowerBasisCoordsIsTorusHermitianIsometryStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PowerBasisCoordsIsTorusHermitianIsometryStatement.lean#L11-L12

import Mathlib
import Definitions.hex_9c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PowerBasisCoordsIsTorusHermitianIsometry
import Mathlib
import Definitions.hex_93.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoordEquivApply
import Definitions.hex_1c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PowerBasisCoordsIsTorusHermitianIsometryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.powerBasisCoords_isTorusHermitianIsometry : ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) (r : ℕ) (P : PPol σ r) (k : Type) [CommRing k] [Algebra F k], IsIsom P k (GlobalTheory.TrUnitLat.gramOne P) 1 (GlobalTheory.TrUnitLat.coordEquiv P k) := by sorry
