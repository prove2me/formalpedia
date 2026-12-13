-- Prove2me | Theorems.hex_94.hex_79.Thm_MindUploadingTheory_lif_first_spike
-- name    : MindUploadingTheory.lif_first_spike
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T17:50:48.85314+00:00
-- url     : https://prove2.me/theorems/94793d53-a1e8-5926-b174-539163dc121c
-- title:
--   The first crossing time of a constant-drive leaky integrator
-- statement:
--   For τ>0 and initial<threshold<equilibrium, the constant-drive leaky integrator reaches threshold for the first time at T=τ log((equilibrium−initial)/(equilibrium−threshold))>0. Its pre-reset mathematical trajectory is below threshold at all 0≤t<T, equal at T, and above threshold at all t>T. The last clause extends the uninterrupted flow and does not describe the reset trajectory.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), D05 model-instantiation requirement. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU ; pinned source: https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . The exact selected mathematical formulation and its restrictions are reproduced in the proposal. Gerstner et al. (2014), Neuronal Dynamics, Chapter 1.3. https://neuronaldynamics.epfl.ch/online/Ch1.S3.html

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_24.hex_4f.Def_MUT_LIFVoltage

namespace MindUploadingTheory

theorem lif_first_spike
    (τ equilibrium initial threshold : ℝ)
    (hτ : 0 < τ) (hi : initial < threshold) (he : threshold < equilibrium) :
    let T := τ * Real.log ((equilibrium - initial) / (equilibrium - threshold))
    0 < T ∧
    lifVoltage τ equilibrium initial T = threshold ∧
    (∀ t : ℝ, 0 ≤ t → t < T →
      lifVoltage τ equilibrium initial t < threshold) ∧
    (∀ t : ℝ, T < t → threshold < lifVoltage τ equilibrium initial t) := by sorry

end MindUploadingTheory
