-- Prove2me | Theorems.hex_cd.hex_27.Thm_GlobalTheory_ZH_DualLattice_smul_mul_smul_inv
-- name    : GlobalTheory.ZH.DualLattice.smul_mul_smul_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:15:47.055359+00:00
-- url     : https://prove2.me/theorems/cd27e3dc-25e1-5378-915b-390be339f8c2
-- title:
--   Dual Lattice: smul mul smul inv
-- statement:
--   The Dual Lattice construction uses the smul mul smul inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SpanEqSpanMinor.lean#L175-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SpanEqSpanMinor.lean#L175-L179

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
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
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.DualLattice
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : Subalgebra o Ω) {J : Type} [Fintype J]
variable [DecidableEq J]
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open Classical
open Matrix
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : Subalgebra o Ω) {J : Type}
  [Fintype J]
variable [DecidableEq J]

theorem GlobalTheory.ZH.DualLattice.smul_mul_smul_inv {G : Matrix J J Ω} (h0 : G.det ≠ 0) {t : Ω}
    (ht : t ≠ 0) : (t⁻¹ • G) * (t • G⁻¹ᵀ)ᵀ = 1 := by sorry
