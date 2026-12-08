-- Prove2me | Theorems.hex_4e.hex_9d.Thm_YardMAC_Degradable_property_3_4_ic_le_min
-- name    : YardMAC.Degradable.property_3_4_ic_le_min
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:26:38.967257+00:00
-- url     : https://prove2.me/theorems/4e9db0a8-b201-5b83-b180-f11982a41a63
-- title:
--   Property (§3.4) — $I_c(A\rangle B)\le\min\{H(A),H(B)\}$
-- statement:
--   For every state $\rho_{AB}$ of a finite-dimensional bipartite system, with marginals $\rho_A=\operatorname{Tr}_B\rho$ and $\rho_B=\operatorname{Tr}_A\rho$,
--   $$I_c(A\rangle B)_\rho\le H(A)_\rho\qquad\text{and}\qquad I_c(A\rangle B)_\rho\le H(B)_\rho,$$
--   i.e. $I_c(A\rangle B)\le\min\{H(A),H(B)\}$. Both bounds are stated.
--
--   Differences from the source:
--   - encoding: Ic(A⟩B) ≤ min{H(A), H(B)} → the conjunction Ic(A⟩B) ≤ H(A) ∧ Ic(A⟩B) ≤ H(B); reason: x ≤ min{a, b} is equivalent to x ≤ a ∧ x ≤ b
-- source:
--   arXiv:quant-ph/0506050v1, Property (§3.4, Ic ≤ min{H(A), H(B)}), p. 48

import Mathlib
import Definitions.hex_33.hex_84.Def_YardMAC_Degradable_Channels

noncomputable section

namespace YardMAC.Degradable

open QAlgorithms

/-- Property (§3.4, `I_c ≤ min{H(A), H(B)}`), p. 48 (PDF 57). For every state `ρ_{AB}`:
`I_c(A⟩B)_ρ ≤ H(A)_ρ` and `I_c(A⟩B)_ρ ≤ H(B)_ρ`, with `ρ_A = Tr_B ρ`, `ρ_B = Tr_A ρ`, in bits. -/
theorem property_3_4_ic_le_min {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensityMatrix ρ) :
    coherentInfo ρ ≤ vnEntropy (traceRight ρ) ∧ coherentInfo ρ ≤ vnEntropy (traceLeft ρ) := by sorry

end YardMAC.Degradable
