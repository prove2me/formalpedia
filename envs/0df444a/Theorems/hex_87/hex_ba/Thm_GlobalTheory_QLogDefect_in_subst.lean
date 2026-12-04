-- Prove2me | Theorems.hex_87.hex_ba.Thm_GlobalTheory_QLogDefect_in_subst
-- name    : GlobalTheory.QLogDefect.in_subst
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:40:44.39875+00:00
-- url     : https://prove2.me/theorems/87ba3215-b726-5dcd-864b-11ac289b454b
-- title:
--   QLog Defect: in subst
-- statement:
--   The QLog Defect construction uses the in subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffNmul.lean#L22-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffNmul.lean#L22-L38

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_39.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffNmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QLogDefect
variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q]

theorem GlobalTheory.QLogDefect.in_subst {σ τ : Type} [Finite σ] {N : Ideal B} {g : MvPowerSeries σ Q}
    (u : σ → MvPowerSeries τ B) (hu : ∀ i, constantCoeff (u i) = 0) (hg : In N g) :
    In N (subst (up Q u) g) := by sorry
