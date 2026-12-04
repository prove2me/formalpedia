-- Prove2me | Theorems.hex_b4.hex_26.Thm_GlobalTheory_Proof_latticeJetsIntegral_iff_integralFrames_jetAt_linAt_list
-- name    : GlobalTheory.Proof.latticeJetsIntegral_iff_integralFrames.jetAt_linAt_list
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T07:08:55.160571+00:00
-- url     : https://prove2.me/theorems/b426f7aa-358c-5068-901f-0ee84861796c
-- title:
--   lattice Jets Integral iff integral Frames: jet At lin At list
-- statement:
--   The lattice Jets Integral iff integral Frames construction uses the jet At lin At list property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatticeJetsIntegralIffIntegralFrames.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatticeJetsIntegralIffIntegralFrames.lean#L24-L30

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

theorem GlobalTheory.Proof.latticeJetsIntegral_iff_integralFrames.jetAt_linAt_list [Fintype σ] [Fintype κ] (c : σ → κ → ℂ_[p]) (l : List κ) (G : MvPowerSeries σ ℂ_[p]) :
    GlobalTheory.IndefiniteRowSideFullHecke.PolynomialIntegralityJets.jetAt (linAt c G) (l.map fun x => Finsupp.single x 1).sum =
      constantCoeff (l.foldl (fun H x => dirDer (fun k => c k x) H) G) := by sorry
