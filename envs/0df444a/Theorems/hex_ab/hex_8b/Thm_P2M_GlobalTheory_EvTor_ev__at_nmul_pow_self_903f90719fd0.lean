-- Prove2me | Theorems.hex_ab.hex_8b.Thm_P2M_GlobalTheory_EvTor_ev__at_nmul_pow_self_903f90719fd0
-- name    : P2M_GlobalTheory_EvTor_ev__at_nmul_pow_self_903f90719fd0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:53:37.576391+00:00
-- url     : https://prove2.me/theorems/ab8b79ab-e05d-57a7-a516-4b37b7667972
-- title:
--   P2 M Global Theory Ev Tor ev  at nmul pow self 903f90719fd0: P2 M Global Theory Ev Tor ev  at nmul pow self 903f90719fd0
-- statement:
--   The P2 M Global Theory Ev Tor ev  at nmul pow self 903f90719fd0 construction uses the P2 M Global Theory Ev Tor ev  at nmul pow self 903f90719fd0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvAtNmulPowSelf.lean#L94-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvAtNmulPowSelf.lean#L94-L148

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNatura
import Definitions.hex_9b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupFormalChartEvNatMultipleEqConvPowerStatement
import Definitions.hex_69.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvAtNmulPowSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EvTor

theorem P2M_GlobalTheory_EvTor_ev__at_nmul_pow_self_903f90719fd0 : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → ∀ (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d), ∀ (n : ℕ) (g : MvPowerSeries (Fin d ⊕ Fin d) O), c.ev₂ n (at2 g (fun i => inL (nmul c.μ (p ^ n) i)) (fun i => inR (nmul c.μ (p ^ n) i))) = algebraMap O (G.A n ⊗[O] G.A n) (constantCoeff g) := by sorry

alias «GlobalTheory».«EvTor».«ev₂_at_nmul_pow_self» := P2M_GlobalTheory_EvTor_ev__at_nmul_pow_self_903f90719fd0
