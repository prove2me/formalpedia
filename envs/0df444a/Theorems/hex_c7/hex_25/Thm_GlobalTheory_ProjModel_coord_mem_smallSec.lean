-- Prove2me | Theorems.hex_c7.hex_25.Thm_GlobalTheory_ProjModel_coord_mem_smallSec
-- name    : GlobalTheory.ProjModel.coord_mem_smallSec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T18:41:30.077528+00:00
-- url     : https://prove2.me/theorems/c7254161-a6e7-5d5a-bf23-a22588f4de43
-- title:
--   Proj Model: coord mem small Sec
-- statement:
--   The Proj Model construction uses the coord mem small Sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RingKrullDimRingOfIntegers.lean#L53-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RingKrullDimRingOfIntegers.lean#L53-L61

import Mathlib
import Definitions.hex_b3.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTangent
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_a7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimRingOfIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts
open GlobalTheory GlobalTheory.ProjModel

theorem GlobalTheory.ProjModel.coord_mem_smallSec (k : Type) [CommRing k] (N : ℕ) (a : Fin (N + 1)) :
    coord k N a ∈ (hermitianTwistingSheaf k N).smallSec := by sorry
