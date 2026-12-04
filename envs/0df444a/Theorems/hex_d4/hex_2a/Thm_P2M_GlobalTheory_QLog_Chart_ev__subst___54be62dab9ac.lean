-- Prove2me | Theorems.hex_d4.hex_2a.Thm_P2M_GlobalTheory_QLog_Chart_ev__subst___54be62dab9ac
-- name    : P2M_GlobalTheory_QLog_Chart_ev__subst___54be62dab9ac
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:43:03.937973+00:00
-- url     : https://prove2.me/theorems/d42a5d56-21c9-55b0-8492-a20554540463
-- title:
--   P2 M Global Theory QLog Chart ev  subst   54be62dab9ac: P2 M Global Theory QLog Chart ev  subst   54be62dab9ac
-- statement:
--   The P2 M Global Theory QLog Chart ev  subst   54be62dab9ac construction uses the P2 M Global Theory QLog Chart ev  subst   54be62dab9ac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHausdorffOfProjective.lean#L90-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHausdorffOfProjective.lean#L90-L99

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNatura
import Definitions.hex_2f.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHausdorffOfProjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open TensorProduct
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.Chart
open GlobalTheory.CEval
variable {p : ℕ} {O : Type} [CommRing O] [IsHausdorff (Ideal.span {(p : O)}) O]
  {G : PDivGroup p O} {d : ℕ} (c : _root_.GlobalTheory.QLog.Chart G d)

theorem P2M_GlobalTheory_QLog_Chart_ev__subst___54be62dab9ac (n : ℕ) (s : MvPowerSeries (Fin d) O) :
    c.ev₂ n (subst c.μ s) = Coalgebra.comul (R := O) (c.ev n s) := by sorry

alias «GlobalTheory».«QLog».«Chart».«ev₂_subst_μ» := P2M_GlobalTheory_QLog_Chart_ev__subst___54be62dab9ac
