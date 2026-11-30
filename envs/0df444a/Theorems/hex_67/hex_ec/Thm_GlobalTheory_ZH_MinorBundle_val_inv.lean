-- Prove2me | Theorems.hex_67.hex_ec.Thm_GlobalTheory_ZH_MinorBundle_val_inv
-- name    : GlobalTheory.ZH.MinorBundle.val_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:27:04.338885+00:00
-- url     : https://prove2.me/theorems/67ec50b9-864e-5759-a94c-76eef669db29
-- title:
--   Minor Bundle: val inv
-- statement:
--   The Minor Bundle construction uses the val inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsBundleOfDividingMaximalMinor.lean#L142-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsBundleOfDividingMaximalMinor.lean#L142-L152

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
import Definitions.hex_72.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisTestLattice
import Definitions.hex_fa.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBundleOfDividingMaximalMinor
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
open Matrix GlobalTheory.ZH.DualLattice
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.MinorBundle
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω} {J : Type} [Fintype J] [DecidableEq J]
  {K : Type} [Field K] {y : Sp K ⟶ M.Z} {ξ : M.Z}

theorem GlobalTheory.ZH.MinorBundle.val_inv (h : Set.range y = {ξ}) {B : Matrix J J Ω} (hB : ∀ i j, B i j ∈ M.O ξ)
    (h0 : (B.map (M.val y)).det ≠ 0) :
    (∀ i j, B⁻¹ i j ∈ M.O ξ) ∧ B⁻¹.map (M.val y) = (B.map (M.val y))⁻¹ := by sorry
