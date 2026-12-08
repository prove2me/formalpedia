-- Prove2me | Theorems.hex_87.hex_26.Thm_QCTradeoff_prop_5_2
-- name    : QCTradeoff.prop_5_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:25:57.925101+00:00
-- url     : https://prove2.me/theorems/872650b9-8133-5270-a0ce-a68c88cca69b
-- title:
--   Proposition 5.2 — $M(E,R)\le M(\{U_k|\phi_i\rangle,p_ia_k\},R)$
-- statement:
--   Let $E=\{|\phi_i\rangle,p_i\}$ be a valid ensemble, $\{a_k\}$ a finite set of probabilities with corresponding unitary operators $U_k$, and $F=\{U_k|\phi_i\rangle,p_ia_k\}_{(i,k)}$. Then $M(E,R)\le M(F,R)$.
--
--   Differences from the source:
--   - encoding: "a set of probabilities {a_k}" → a probability vector on a finite index type κ; reason: F is a finite ensemble, as all ensembles of Sections 2-9
--   - encoding: finite alphabet J of any size in M(E, R) → J = Fin k for every k; reason: every finite alphabet is in bijection with some Fin k
--   - encoding: S(A : C), S(A : B|C) of the state (17) (Eqs. (18)-(19)) → H(l : j) and Σ_j q_j χ(E_j) (the expressions of p. 10 and Eq. (21)); reason: the paper's own identities for the cq state (17); same values
-- source:
--   P. Hayden, R. Jozsa, A. Winter, Trading quantum for classical resources in quantum data compression, arXiv:quant-ph/0204038v1, Proposition 5.2, p. 27

import Mathlib
import Definitions.hex_9f.hex_50.Def_QCTradeoff_VisibleCode

set_option autoImplicit false

open Matrix

namespace QCTradeoff

/-- **Proposition 5.2** (arXiv:quant-ph/0204038v1, p. 27). Let `E = {|ϕ_i⟩, p_i}` be an ensemble, `{a_k}`
probabilities with unitaries `U_k`, and `F = {U_k |ϕ_i⟩, p_i a_k}` (labels `(i, k)`). Then
`M(E, R) ≤ M(F, R)`. -/
theorem prop_5_2 {ι κ H : Type} [Fintype ι] [Fintype κ] [Fintype H] [DecidableEq H]
    (E : Ensemble ι H) (hE : E.IsValid) (a : κ → ℝ) (ha : IsProbVec a)
    (U : κ → Matrix H H ℂ) (hU : ∀ k, U k ∈ Matrix.unitaryGroup H ℂ) (R : ℝ) :
    Mfun E R ≤ Mfun (⟨fun ik => (U ik.2).mulVec (E.ψ ik.1), fun ik => E.p ik.1 * a ik.2⟩ :
      Ensemble (ι × κ) H) R := by sorry

end QCTradeoff
