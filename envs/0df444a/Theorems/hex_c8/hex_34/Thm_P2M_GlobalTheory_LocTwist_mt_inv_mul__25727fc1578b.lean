-- Prove2me | Theorems.hex_c8.hex_34.Thm_P2M_GlobalTheory_LocTwist_mt_inv_mul__25727fc1578b
-- name    : P2M_GlobalTheory_LocTwist_mt_inv_mul__25727fc1578b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T22:31:11.325518+00:00
-- url     : https://prove2.me/theorems/c8347190-26b8-59ce-a83a-a26fcf69b4db
-- title:
--   P2 M Global Theory Loc Twist mt inv mul  25727fc1578b: P2 M Global Theory Loc Twist mt inv mul  25727fc1578b
-- statement:
--   The P2 M Global Theory Loc Twist mt inv mul  25727fc1578b construction uses the P2 M Global Theory Loc Twist mt inv mul  25727fc1578b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ConjSplitLocalModelBySupportedPair.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ConjSplitLocalModelBySupportedPair.lean#L41-L43

import Mathlib
import Definitions.hex_2f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LawLoc
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_70.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjSplitLocalModelBySupportedPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod GlobalTheory.LocOm
open GlobalTheory GlobalTheory.LocTwist
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
variable {D : D7} (p : Place D k)

theorem P2M_GlobalTheory_LocTwist_mt_inv_mul__25727fc1578b {S : HSp D} (g : GA D S) : mt S g⁻¹ * mt S g = 1 := by sorry

alias «GlobalTheory».«LocTwist».«mt_inv_mul'» := P2M_GlobalTheory_LocTwist_mt_inv_mul__25727fc1578b
