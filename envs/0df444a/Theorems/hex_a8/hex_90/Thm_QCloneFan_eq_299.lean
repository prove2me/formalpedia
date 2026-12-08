-- Prove2me | Theorems.hex_a8.hex_90.Thm_QCloneFan_eq_299
-- name    : QCloneFan.eq_299
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:18:11.576833+00:00
-- url     : https://prove2.me/theorems/a8901d20-c6a8-5037-8a79-447815ae81c6
-- title:
--   Eq. (299) — the Gaussian single clone (298) has fidelity 1/(1 + σ²) with every coherent state
-- statement:
--   For every `σ² = s ≥ 0` and every coherent state `|α⟩`, the single-clone state (298) `(1/(πs))∫ d²β e^{−|β|²/s} D(β)|α⟩⟨α|D(β)†` has fidelity `f = ⟨α|ρ₁|α⟩ = 1/(1 + s)`, the same for every `α` (`s = 0`: `ρ₁ = |α⟩⟨α|`, `f = 1`).
--
--   Differences from the source:
--   - encoding: D(β)|α⟩⟨α|D(β)† → |α+β⟩⟨α+β| in Fock-basis entries; reason: D(β)|α⟩ = e^{i Im(βα*)}|α+β⟩; the phase cancels
--   - generalization: σ_{N,M} > 0 in (298) → s ≥ 0, with s = 0 meaning |α⟩⟨α| (f = 1); reason: the limit σ → 0 of (298); s > 0 is the source case
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. VIII.A, Eq. (299), p. 67

import Mathlib
import Definitions.hex_fe.hex_26.Def_QCloneFan_Gaussian

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. VIII.A, Eq. (299)** (arXiv:1301.2956v4, p. 67). For every `σ² = s ≥ 0` and every coherent
state `|α⟩`, the single-clone state (298) `(1/(πs))∫ d²β e^{−|β|²/s} D(β)|α⟩⟨α|D(β)†` has fidelity
`f = ⟨α|ρ₁|α⟩ = 1/(1 + s)`, the same for every `α` (`s = 0`: `ρ₁ = |α⟩⟨α|`, `f = 1`). -/
theorem eq_299 (s : ℝ) (hs : 0 ≤ s) (α : ℂ) : mixFid s α = ((1 / (1 + s) : ℝ) : ℂ) := by sorry

end QCloneFan
