-- Prove2me | Theorems.hex_5f.hex_3b.Thm_PositivityTheory_HtPt_Ra_lifts
-- name    : PositivityTheory.HtPt.Ra.lifts
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:26:41.100806+00:00
-- url     : https://prove2.me/theorems/5f3b6cad-ffb5-433c-bdf8-1f0dba9da1fa
-- title:
--   Ra: lifts
-- statement:
--   The Ra construction uses the lifts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RaCpaf.lean#L95-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RaCpaf.lean#L95-L160

import Definitions.hex_76.hex_01.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RaChar
import Definitions.hex_67.hex_0d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RaTlog
import Definitions.hex_56.hex_b6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RaCpaf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ra

theorem PositivityTheory.HtPt.Ra.lifts : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → v (p : C) < 1 → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (AA : HopfOrder (C := C) R (ι → ZMod p)), ∀ (l : ι → R) (ε : R), ε • l ∈ afLat p AA.carrier → v (p : C) ≤ v (algebraMap R C ε) ^ (p - 1) → ∃ u : (ι → ZMod p) → C, (fun x => algebraMap R C ε * u x) ∈ afFun p AA.carrier ∧ (∀ x, v (u x) ≤ 1) ∧ ∀ x, v (u x - algebraMap R C (∑ i, l i * ((x i).val : R))) < 1 := by sorry
