-- Prove2me | Theorems.hex_b3.hex_13.Thm_GlobalTheory_ZH_MinorBundle_val_det
-- name    : GlobalTheory.ZH.MinorBundle.val_det
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:49:27.914581+00:00
-- url     : https://prove2.me/theorems/b3139f4c-1f44-4836-b754-e21211723e0c
-- title:
--   Minor Bundle: val det
-- statement:
--   The Minor Bundle construction uses the val det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsBundleOfDividingMaximalMinor.lean#L134-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsBundleOfDividingMaximalMinor.lean#L134-L140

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

theorem GlobalTheory.ZH.MinorBundle.val_det (h : ∀ w, y w ⤳ ξ) {B : Matrix J J Ω} (hB : ∀ i j, B i j ∈ M.O ξ) :
    M.val y B.det = (B.map (M.val y)).det := by sorry
