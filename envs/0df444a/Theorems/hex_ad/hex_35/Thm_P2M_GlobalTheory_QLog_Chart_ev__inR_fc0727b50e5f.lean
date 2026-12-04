-- Prove2me | Theorems.hex_ad.hex_35.Thm_P2M_GlobalTheory_QLog_Chart_ev__inR_fc0727b50e5f
-- name    : P2M_GlobalTheory_QLog_Chart_ev__inR_fc0727b50e5f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:42:55.455895+00:00
-- url     : https://prove2.me/theorems/ad35fb65-3e78-5528-b36d-ad84ce6dd692
-- title:
--   P2 M Global Theory QLog Chart ev  in R fc0727b50e5f: P2 M Global Theory QLog Chart ev  in R fc0727b50e5f
-- statement:
--   The P2 M Global Theory QLog Chart ev  in R fc0727b50e5f construction uses the P2 M Global Theory QLog Chart ev  in R fc0727b50e5f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHausdorffOfProjective.lean#L112-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHausdorffOfProjective.lean#L112-L123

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

theorem P2M_GlobalTheory_QLog_Chart_ev__inR_fc0727b50e5f (n : ℕ) (s : MvPowerSeries (Fin d) O) :
    c.ev₂ n (inR s) = (1 : G.A n) ⊗ₜ[O] c.ev n s := by sorry

alias «GlobalTheory».«QLog».«Chart».«ev₂_inR» := P2M_GlobalTheory_QLog_Chart_ev__inR_fc0727b50e5f
