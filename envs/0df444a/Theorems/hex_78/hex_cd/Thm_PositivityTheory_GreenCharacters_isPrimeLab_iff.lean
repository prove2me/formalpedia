-- Prove2me | Theorems.hex_78.hex_cd.Thm_PositivityTheory_GreenCharacters_isPrimeLab_iff
-- name    : PositivityTheory.GreenCharacters.isPrimeLab_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:05:10.700917+00:00
-- url     : https://prove2.me/theorems/78cd32e1-a685-5d0b-aaf7-4e6a33991d81
-- title:
--   Green Characters: is Prime Lab iff
-- statement:
--   The Green Characters construction uses the is Prime Lab iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FiniteTypeHarishChandra/GreenCuspLabels/GreenCuspidal.lean#L182-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FiniteTypeHarishChandra/GreenCuspLabels/GreenCuspidal.lean#L182-L196

import Definitions.hex_47.hex_8b.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_LabelMapNonempty
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_0f.hex_a9.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_GreenCuspLabels_GreenCuspidal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial CategoryTheory
open Formalism.IrreducibleCountingLemmas.TYPES hiding zIdem IsCuspidal rootsBar
open ReciprocityTheory.Ty.Fin GlobalTheory.GLq GlobalTheory.CompanionTheory.TyFin.CuspIff GlobalTheory.CompanionTheory.TyFin.CuspLabel
noncomputable section
open PositivityTheory PositivityTheory.GreenCharacters
variable {g : ℕ} [Fact g.Prime]

theorem PositivityTheory.GreenCharacters.isPrimeLab_iff {d : ℕ} {P : (ZMod g)[X]} :
    IsPrimeLab d P ↔ P.Monic ∧ Irreducible P ∧ P ≠ X ∧ P.natDegree = d := by sorry
