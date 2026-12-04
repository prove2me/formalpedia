-- Prove2me | Theorems.hex_70.hex_b1.Thm_GlobalTheory_CompanionTheory_ApproxK_fub
-- name    : GlobalTheory.CompanionTheory.ApproxK.fub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:27:50.010249+00:00
-- url     : https://prove2.me/theorems/70b1f74c-0a0d-5cb1-9dc7-8572723bbf9d
-- title:
--   Approx K: fub
-- statement:
--   The Approx K construction uses the fub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/L1NormSectionBound.lean#L161-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/L1NormSectionBound.lean#L161-L182

import Mathlib
import Definitions.hex_80.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageDerivativeL1Bound
import Definitions.hex_05.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelUniqueness
import Definitions.hex_72.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_L1NormSectionBound
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology Filter
open scoped ContDiff InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ApproxK
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveK
open GlobalTheory.CompanionTheory.KerUniq
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace msK
variable {n : ℕ}
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_21
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_22
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_23
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_25
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_27
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_29
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_32
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_33
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_35
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_36
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_37
variable {E : KMod n} {β : Mat n → ℝ}

theorem GlobalTheory.CompanionTheory.ApproxK.fub {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {_ : MeasurableSpace (G n)} [BorelSpace (G n)]
    (μ : Measure (G n)) [μ.IsHaarMeasure] {h : G n → ℝ} (hh : Continuous h) (hc : HasCompactSupport h)
    {a : G n → UK n → W} (ha : Continuous (Function.uncurry a)) :
    Integrable (fun y => ∫ κ : UK n, h (y * emb κ) • a y κ ∂nu n) μ ∧
    ∫ y, ∫ κ : UK n, h (y * emb κ) • a y κ ∂nu n ∂μ = ∫ κ : UK n, ∫ y, h y • a (y * (emb κ)⁻¹) κ ∂μ ∂nu n := by sorry
