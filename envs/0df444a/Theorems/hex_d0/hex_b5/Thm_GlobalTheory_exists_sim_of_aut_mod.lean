-- Prove2me | Theorems.hex_d0.hex_b5.Thm_GlobalTheory_exists_sim_of_aut_mod
-- name    : GlobalTheory.exists_sim_of_aut_mod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:06:31.787827+00:00
-- url     : https://prove2.me/theorems/d0b578e7-68a3-5f60-9d30-cb998e61aa0a
-- title:
--   Global Theory: exists sim of aut mod
-- statement:
--   The Global Theory construction uses the exists sim of aut mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsSimilitudeOfAutModLevelIdeal.lean#L170-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsSimilitudeOfAutModLevelIdeal.lean#L170-L287

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_1b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModNOfDvdModulus
import Definitions.hex_00.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSimilitudeOfAutModLevelIdeal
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
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
open GlobalTheory
open SimMb

theorem GlobalTheory.exists_sim_of_aut_mod : ∀ (E : Type) [Field E] [NumberField E]
    [NumberField.IsCMField E] (H : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (D : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H) (l : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) (A : ℕ)
    (g : D.La →ₗ[NumberField.RingOfIntegers E] D.La), 1 ≤ D.p + D.q → 0 < A → A.Coprime l.M →
    (∀ x, g x ∈ l.Mb • (⊤ : Submodule (NumberField.RingOfIntegers E) D.La) →
      x ∈ l.Mb • (⊤ : Submodule (NumberField.RingOfIntegers E) D.La)) →
    ∃ ω : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Sim D, (∀ x, ω.f l.M x - g x ∈ l.Mb • (⊤ : Submodule (NumberField.RingOfIntegers E) D.La)) ∧
      (∀ x, D.ModN A (ω.f A x - x)) ∧ (A : ℤ) ∣ ω.ν A - 1 := by sorry
