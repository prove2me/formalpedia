-- Prove2me | Theorems.hex_d9.hex_da.Thm_P2M_GlobalTheory_FinPl_ExtZero_RowSB_halfInd_ne_zero_iff__91bb7ef0ece2
-- name    : P2M_GlobalTheory_FinPl_ExtZero_RowSB_halfInd_ne_zero_iff__91bb7ef0ece2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T01:33:06.07718+00:00
-- url     : https://prove2.me/theorems/d9da9ac2-5d80-584a-805a-e56699d3e0c9
-- title:
--   P2 M Global Theory Fin Pl Ext Zero Row SB half Ind ne zero iff  91bb7ef0ece2: P2 M Global Theory Fin Pl Ext Zero Row SB half Ind ne zero iff  91bb7ef0ece2
-- statement:
--   The P2 M Global Theory Fin Pl Ext Zero Row SB half Ind ne zero iff  91bb7ef0ece2 construction uses the P2 M Global Theory Fin Pl Ext Zero Row SB half Ind ne zero iff  91bb7ef0ece2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSchwartzBruhatHalfTargetBoxDualIndicator.lean#L105-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSchwartzBruhatHalfTargetBoxDualIndicator.lean#L105-L108

import Mathlib
import Definitions.hex_86.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatIndLastKerRow
import Definitions.hex_d9.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSchwartzBruhatHalfTargetBoxDualIndicator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer InDual)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.ExtZero
open GlobalTheory.FinPl.ExtZero.RowSB
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {p : SplitPt D k} {n : Type} [Fintype n] [DecidableEq n]

theorem P2M_GlobalTheory_FinPl_ExtZero_RowSB_halfInd_ne_zero_iff__91bb7ef0ece2 {e : AE D} {a b : ℕ} (Λ : AddSubgroup (Mx D a b)) (t : Mx D a b) :
    halfInd e Λ t ≠ 0 ↔ t ∈ Λ ∧ IsHalf e t := by sorry

alias «GlobalTheory».«FinPl».«ExtZero».«RowSB».«halfInd_ne_zero_iff'» := P2M_GlobalTheory_FinPl_ExtZero_RowSB_halfInd_ne_zero_iff__91bb7ef0ece2
