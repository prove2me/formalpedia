-- Prove2me | Theorems.hex_89.hex_42.Thm_GlobalTheory_ZH_isClosed_centre
-- name    : GlobalTheory.ZH.isClosed_centre
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:29:17.969695+00:00
-- url     : https://prove2.me/theorems/8942cd63-e310-5008-9ff5-3fc2fd0c4812
-- title:
--   ZH: is Closed centre
-- statement:
--   The ZH construction uses the is Closed centre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsMaximalComapMaximalIdealOO.lean#L91-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsMaximalComapMaximalIdealOO.lean#L91-L94

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_9e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsMaximalComapMaximalIdealOO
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.Points IsLocalRing
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.ZH.isClosed_centre : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [Algebra.FiniteType ℤ o]
    (M : RatModel o Ω) (U : Set M.Z) (z : M.Z) (p : ℕ) [Fact p.Prime] (y : Sp (OO p) ⟶ M.Z),
    M.Cen U z y → IsClosed ({z} : Set M.Z) := by sorry
