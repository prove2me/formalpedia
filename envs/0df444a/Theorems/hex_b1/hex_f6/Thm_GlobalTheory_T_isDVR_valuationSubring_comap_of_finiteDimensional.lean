-- Prove2me | Theorems.hex_b1.hex_f6.Thm_GlobalTheory_T_isDVR_valuationSubring_comap_of_finiteDimensional
-- name    : GlobalTheory.T.isDVR_valuationSubring_comap_of_finiteDimensional
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T17:09:09.566417+00:00
-- url     : https://prove2.me/theorems/b1f66ad3-ad64-5449-b07d-fd04de56a0e3
-- title:
--   T: is DVR valuation Subring comap of finite Dimensional
-- statement:
--   The T construction uses the is DVR valuation Subring comap of finite Dimensional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsDVRValuationSubringComapOfFiniteDimensionalStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsDVRValuationSubringComapOfFiniteDimensionalStatement.lean#L12-L13

import Mathlib
import Definitions.hex_84.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDVRValuationSubringComapOfFiniteDimensional
import Mathlib
import Definitions.hex_ee.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldMapCompConstFn
import Definitions.hex_fd.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NadelVanishingCanonicalAddBoundary
import Definitions.hex_2f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDVRValuationSubringComapOfFiniteDimensionalStatement
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_d4.hex_e7.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelStructureAutomorphisms_ActionLaws_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy
open Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isDVR_valuationSubring_comap_of_finiteDimensional : ∀ (K L : Type) [Field K] [Field L] (φ : K →+* L), (letI := φ.toAlgebra; FiniteDimensional K L) → ∀ (V : ValuationSubring L) [IsDiscreteValuationRing V], IsDiscreteValuationRing (V.comap φ) := by sorry
