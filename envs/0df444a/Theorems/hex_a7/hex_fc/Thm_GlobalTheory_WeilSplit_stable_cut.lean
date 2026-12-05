-- Prove2me | Theorems.hex_a7.hex_fc.Thm_GlobalTheory_WeilSplit_stable_cut
-- name    : GlobalTheory.WeilSplit.stable_cut
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:48:46.66155+00:00
-- url     : https://prove2.me/theorems/a7fcb83d-6772-5d8c-9ab8-501f017e3ba8
-- title:
--   Weil Split: stable cut
-- statement:
--   The Weil Split construction uses the stable cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IdempotentMulCutSubOneEntry.lean#L149-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IdempotentMulCutSubOneEntry.lean#L149-L160

import Mathlib
import Definitions.hex_a7.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitSumStabLattice
import Definitions.hex_e1.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceWeilRepLatticeVacuumCharacter
import Definitions.hex_60.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepSchrodingerModelHalfSubstitution
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulCutSubOneEntry
import Theorems.hex_58.hex_ea.Thm_GlobalTheory_AdelicLatMove_mt_mul
import Theorems.hex_87.hex_fb.Thm_GlobalTheory_AdelicLatMove_mt_one
import Theorems.hex_5d.hex_ef.Thm_GlobalTheory_WeilVacMove_mt_mul
import Theorems.hex_3e.hex_f0.Thm_GlobalTheory_WeilVacMove_mt_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.WeilSplit
variable {D : D7}
open GlobalTheory.AdelicLatMove (mt_mul mt_one)
variable {b : AE D} (hb : b * b = b) (hc : cA D b = b)
variable {S T : HSp D}

theorem GlobalTheory.WeilSplit.stable_cut {LS : Set (Fin S.rank → D.host.E)} {LT : Set (Fin T.rank → D.host.E)} {g : GA D S} {h : GA D T}
    (H : ∀ u, u ∈ (latO S T LS LT fun _ => True) ↔ actO S T g h u ∈ latO S T LS LT fun _ => True) :
    ∀ u, u ∈ (latO S T LS LT fun _ => True) ↔
      actO S T (cut b hb hc S g) (cut b hb hc T h) u ∈ latO S T LS LT fun _ => True := by sorry
