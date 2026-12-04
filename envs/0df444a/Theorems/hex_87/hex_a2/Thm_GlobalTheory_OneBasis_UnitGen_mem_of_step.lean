-- Prove2me | Theorems.hex_87.hex_a2.Thm_GlobalTheory_OneBasis_UnitGen_mem_of_step
-- name    : GlobalTheory.OneBasis.UnitGen.mem_of_step
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:20:35.884597+00:00
-- url     : https://prove2.me/theorems/87a2df9a-af39-533e-9a20-860d70f4bb5d
-- title:
--   Unit Gen: mem of step
-- statement:
--   The Unit Gen construction uses the mem of step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TorusExtensionTorsionMemUnitThetaConstantGroup.lean#L19-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TorusExtensionTorsionMemUnitThetaConstantGroup.lean#L19-L30

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_e3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtOntoDivisibleKernel
import Definitions.hex_c3.hex_34.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionIdentificationWithPairingStatement
import Definitions.hex_8f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionMapsCompatibleInLevelStatement
import Definitions.hex_33.hex_de.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaConstantValuationsUnitsEveryCosetStatement
import Definitions.hex_3c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusExtensionTorsionMemUnitThetaConstantGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
noncomputable section
open GlobalTheory GlobalTheory.OneBasis GlobalTheory.OneBasis.UnitGen
open GlobalTheory.TorusExt

theorem GlobalTheory.OneBasis.UnitGen.mem_of_step {M T : Type} [CommGroup M] (S : Subgroup M) (φ : T → M) (n j : ℕ) (h₀ : ∀ t, φ t ^ (n ^ j) = 1)
    (h : ∀ t, ∃ s ∈ S, ∃ t', φ t = s * φ t' ^ n) (t : T) : φ t ∈ S := by sorry
