-- Prove2me | Theorems.hex_61.hex_41.Thm_GlobalTheory_LieLin_constantCoeff_subst_of
-- name    : GlobalTheory.LieLin.constantCoeff_subst_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:29:52.450482+00:00
-- url     : https://prove2.me/theorems/6141fd4a-e14e-5b34-8cb8-9a36d7ae06fe
-- title:
--   Lie Lin: constant Coeff subst of
-- statement:
--   The Lie Lin construction uses the constant Coeff subst of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivGroupDualTangentLinearKillsIntegral.lean#L47-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivGroupDualTangentLinearKillsIntegral.lean#L47-L60

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_39.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffNmul
import Definitions.hex_a1.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartEvNmulPowSelf
import Definitions.hex_3e.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupDualTangentLinearKillsIntegral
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
open GlobalTheory GlobalTheory.LieLin
variable {p : ℕ} {O : Type} [CommRing O]
variable {G : PDivGroup p O}
variable {σ τ R : Type} [CommRing R] [Finite σ]

theorem GlobalTheory.LieLin.constantCoeff_subst_of {a : σ → MvPowerSeries τ R} (ha0 : ∀ i, constantCoeff (a i) = 0)
    (f : MvPowerSeries σ R) : constantCoeff (subst a f) = constantCoeff f := by sorry
