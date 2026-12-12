-- Prove2me | Theorems.hex_c4.hex_f6.Thm_GlobalTheory_Desc_ToModel_pow_mem
-- name    : GlobalTheory.Desc.ToModel.pow_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:15:40.847767+00:00
-- url     : https://prove2.me/theorems/c4f6d6a5-89b2-5a2c-8da5-e8e9d556e0d9
-- title:
--   To Model: pow mem
-- statement:
--   The To Model construction uses the pow mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMapIntegralSchemeToGradedProjModel.lean#L103-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMapIntegralSchemeToGradedProjModel.lean#L103-L107

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_6c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlueMorphismsIntegralAgreeAtGenericPointStatement
import Definitions.hex_fa.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularAndUnitPreservedByFunctionFieldCompatibleStatement
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointCompStructureEqSpecMapConstantsStatement
import Definitions.hex_1a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomToAffineOpenOfFunctionFieldMapRegularStatement
import Definitions.hex_eb.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMapIntegralSchemeToGradedProjModel
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
open GlobalTheory GlobalTheory.Desc GlobalTheory.Desc.ToModel

theorem GlobalTheory.Desc.ToModel.pow_mem {R F : Type} [CommRing R] [Field F] {c₀ : R →+* F} {N : ℕ → Set F} (hN : GradedFam c₀ N)
    {k : ℕ} {b : F} (hb : b ∈ N k) (n : ℕ) : b ^ n ∈ N (k * n) := by sorry
