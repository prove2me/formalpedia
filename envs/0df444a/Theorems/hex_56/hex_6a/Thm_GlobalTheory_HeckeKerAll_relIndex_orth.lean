-- Prove2me | Theorems.hex_56.hex_6a.Thm_GlobalTheory_HeckeKerAll_relIndex_orth
-- name    : GlobalTheory.HeckeKerAll.relIndex_orth
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:38:19.239889+00:00
-- url     : https://prove2.me/theorems/566a9105-adc7-49f7-9889-5379264bed23
-- title:
--   Hecke Ker All: rel Index orth
-- statement:
--   The Hecke Ker All construction uses the rel Index orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsNsmulOfDvd.lean#L45-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsNsmulOfDvd.lean#L45-L130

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

theorem GlobalTheory.HeckeKerAll.relIndex_orth {M : Type} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] (B : M →+ M →+ ℤ)
    (hB : Function.Bijective B) {m : ℕ} (hm : m ≠ 0) (C D : AddSubgroup M)
    (hC : (nsmulAddMonoidHom (α := M) m).range ≤ C) (hD : ∀ x, x ∈ D ↔ ∀ y ∈ C, (m : ℤ) ∣ B x y) :
    (nsmulAddMonoidHom (α := M) m).range.relIndex C * (nsmulAddMonoidHom (α := M) m).range.relIndex D =
      m ^ Module.finrank ℤ M := by sorry
