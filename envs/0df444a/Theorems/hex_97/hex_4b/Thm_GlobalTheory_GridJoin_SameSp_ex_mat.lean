-- Prove2me | Theorems.hex_97.hex_4b.Thm_GlobalTheory_GridJoin_SameSp_ex_mat
-- name    : GlobalTheory.GridJoin.SameSp.ex_mat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:01:46.434048+00:00
-- url     : https://prove2.me/theorems/974be0ae-f908-53df-8809-2cfec82f587d
-- title:
--   Same Sp: ex mat
-- statement:
--   The Same Sp construction uses the ex mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOrthogonalSumLatticeSameLatticedSpace.lean#L172-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOrthogonalSumLatticeSameLatticedSpace.lean#L172-L175

import Mathlib
import Definitions.hex_d5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NodeAgree
import Definitions.hex_66.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReLatSelf
import Definitions.hex_fc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOrthogonalSumLatticeSameLatticedSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GridJoin
open GlobalTheory.ChiGrid GlobalTheory.VolRatioCompare
variable {D : D7}
variable {T : Type} {L : LevCh D T} {sc : Consts}
variable {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}

theorem GlobalTheory.GridJoin.SameSp.ex_mat {V V' : HSp D} (h : SameSp V V') (s : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) :
    ∃ s' : D.what₂.Tau → Matrix (Fin V'.rank) (Fin V'.rank) ℂ, HEq s' s := by sorry
