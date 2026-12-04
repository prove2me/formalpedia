-- Prove2me | Theorems.hex_7f.hex_d8.Thm_GlobalTheory_Proof_latticeJetsIntegral_iff_integralFrames_jetsIntegral_iff
-- name    : GlobalTheory.Proof.latticeJetsIntegral_iff_integralFrames.jetsIntegral_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:59:54.313857+00:00
-- url     : https://prove2.me/theorems/7fd8a8ef-a64d-5996-857f-bba59355eaa6
-- title:
--   lattice Jets Integral iff integral Frames: jets Integral iff
-- statement:
--   The lattice Jets Integral iff integral Frames construction uses the jets Integral iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatticeJetsIntegralIffIntegralFrames.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatticeJetsIntegralIffIntegralFrames.lean#L19-L22

import Mathlib
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_f1.hex_f8.Def_Formalism_GaussJetBounds_StatementN
import Definitions.hex_fa.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DerivationCoordinateChange
import Definitions.hex_dd.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeJetsIntegralIffIntegralFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric Classical
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.latticeJetsIntegral_iff_integralFrames
open MvPowerSeries GlobalTheory.Proof.DirectionalDerivative
variable {p : ℕ} [Fact p.Prime] {σ κ : Type}

theorem GlobalTheory.Proof.latticeJetsIntegral_iff_integralFrames.jetsIntegral_iff (G : MvPowerSeries κ ℂ_[p]) :
    JetsIntegral G ↔ GlobalTheory.IndefiniteRowSideFullHecke.PolynomialIntegralityJets.JetsIntegral G := by sorry
