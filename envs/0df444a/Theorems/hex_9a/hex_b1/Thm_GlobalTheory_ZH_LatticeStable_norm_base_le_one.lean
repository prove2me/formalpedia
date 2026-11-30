-- Prove2me | Theorems.hex_9a.hex_b1.Thm_GlobalTheory_ZH_LatticeStable_norm_base_le_one
-- name    : GlobalTheory.ZH.LatticeStable.norm_base_le_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:27:04.769773+00:00
-- url     : https://prove2.me/theorems/9ab19848-0f81-5e36-a7ec-b7c54aefe49e
-- title:
--   Lattice Stable: norm base le one
-- statement:
--   The Lattice Stable construction uses the norm base le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/EEContainsStableWeightZero.lean#L143-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/EEContainsStableWeightZero.lean#L143-L146

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AddHomExtSingle
import Definitions.hex_28.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisLatticeNear
import Definitions.hex_cc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemSpanRowsIffCoordsMem
import Definitions.hex_72.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisTestLattice
import Definitions.hex_dc.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EEContainsStableWeightZero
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
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.LatticeStable
open FreeNear TestBasis
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
variable {p : ℕ} [Fact p.Prime] {y₀ : S.R →+* PadicAlgCl p} (τ : S.Test p y₀)
variable {M : RatModel o Ω} {U₀ : M.Z.Opens}

theorem GlobalTheory.ZH.LatticeStable.norm_base_le_one {U₁ : Set M.Z} {z : M.Z} {y : Sp (OO p) ⟶ M.Z} (hc : M.Cen U₁ z y) (hat : S.At M y y₀)
    (a : o) : ‖y₀ (algebraMap o S.R a)‖ ≤ 1 := by sorry
