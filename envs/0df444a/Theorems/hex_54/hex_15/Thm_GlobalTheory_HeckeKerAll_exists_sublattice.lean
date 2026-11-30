-- Prove2me | Theorems.hex_54.hex_15.Thm_GlobalTheory_HeckeKerAll_exists_sublattice
-- name    : GlobalTheory.HeckeKerAll.exists_sublattice
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:39:00.26396+00:00
-- url     : https://prove2.me/theorems/5415b6d5-00de-4c82-a46f-496e95d770e3
-- title:
--   Hecke Ker All: exists sublattice
-- statement:
--   The Hecke Ker All construction uses the exists sublattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsNsmulOfDvd.lean#L132-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsNsmulOfDvd.lean#L132-L177

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_7d.hex_63.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_HeckeKerZero
import Definitions.hex_8b.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsNsmulOfDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.HeckeKerAll
open GlobalTheory.HeckeTate GlobalTheory.HeckeKerModel

theorem GlobalTheory.HeckeKerAll.exists_sublattice {R : Type} [CommRing R] [IsDedekindDomain R] {M : Type} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.IsTorsionFree R M] (P : Ideal R) (hP : P.IsMaximal) {i : ℕ}
    (hi : i ≤ Module.finrank R M) :
    ∃ L : Submodule R M, (∀ a ∈ P, ∀ x, a • x ∈ L) ∧ L.toAddSubgroup.index = Nat.card (R ⧸ P) ^ i := by sorry
