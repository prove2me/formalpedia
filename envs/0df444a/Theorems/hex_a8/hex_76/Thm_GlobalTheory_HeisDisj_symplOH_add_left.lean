-- Prove2me | Theorems.hex_a8.hex_76.Thm_GlobalTheory_HeisDisj_symplOH_add_left
-- name    : GlobalTheory.HeisDisj.symplOH_add_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T21:04:38.712007+00:00
-- url     : https://prove2.me/theorems/a876a7b3-dcfc-550e-9a6c-75de9390cf35
-- title:
--   Heis Disj: sympl OH add left
-- statement:
--   The Heis Disj construction uses the sympl OH add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeisenbergOperatorDisjointSupportSmulAdd.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeisenbergOperatorDisjointSupportSmulAdd.lean#L28-L30

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_a1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergOperatorDisjointSupportSmulAdd
import Theorems.hex_c5.hex_35.Thm_GlobalTheory_OrientedHeis_symplOH_add_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeisDisj
variable {D : D7}

theorem GlobalTheory.HeisDisj.symplOH_add_left (S T : HSp D) (x x' y : WO S T) :
    symplOH S T (x + x') y = symplOH S T x y + symplOH S T x' y := by sorry
