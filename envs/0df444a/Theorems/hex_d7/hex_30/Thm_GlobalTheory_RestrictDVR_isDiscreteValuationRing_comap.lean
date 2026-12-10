-- Prove2me | Theorems.hex_d7.hex_30.Thm_GlobalTheory_RestrictDVR_isDiscreteValuationRing_comap
-- name    : GlobalTheory.RestrictDVR.isDiscreteValuationRing_comap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T14:51:44.067848+00:00
-- url     : https://prove2.me/theorems/d730bcf9-3161-5952-b910-bde936a0230c
-- title:
--   Restrict DVR: is Discrete Valuation Ring comap
-- statement:
--   The Restrict DVR construction uses the is Discrete Valuation Ring comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsDVRValuationSubringComapOfFiniteDimensional.lean#L11-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsDVRValuationSubringComapOfFiniteDimensional.lean#L11-L85

import Mathlib
import Definitions.hex_ee.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldMapCompConstFn
import Definitions.hex_fd.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NadelVanishingCanonicalAddBoundary
import Definitions.hex_84.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDVRValuationSubringComapOfFiniteDimensional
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
open GlobalTheory GlobalTheory.RestrictDVR

theorem GlobalTheory.RestrictDVR.isDiscreteValuationRing_comap (K L : Type) [Field K] [Field L] (φ : K →+* L)
    (hfin : (letI := φ.toAlgebra; FiniteDimensional K L))
    (V : ValuationSubring L) [IsDiscreteValuationRing V] :
    IsDiscreteValuationRing (V.comap φ) := by sorry
