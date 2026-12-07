-- Prove2me | Theorems.hex_48.hex_f6.Thm_GlobalTheory_VacLoc_indicatorAdele_union_of_disjoint
-- name    : GlobalTheory.VacLoc.indicatorAdele_union_of_disjoint
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:07:06.053434+00:00
-- url     : https://prove2.me/theorems/48f6faf4-3976-5281-890f-d8d25c7195f9
-- title:
--   Vac Loc: indicator Adele union of disjoint
-- statement:
--   The Vac Loc construction uses the indicator Adele union of disjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EvalVIndP.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EvalVIndP.lean#L31-L34

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_a6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EvalVIndP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer
open IsDedekindDomain NumberField
open GlobalTheory GlobalTheory.VacLoc
variable {D : D7}
open scoped Classical

theorem GlobalTheory.VacLoc.indicatorAdele_union_of_disjoint {X Y : Set (Pl D)} (h : Disjoint X Y) : indP D X + indP D Y = indP D (X ∪ Y) := by sorry
