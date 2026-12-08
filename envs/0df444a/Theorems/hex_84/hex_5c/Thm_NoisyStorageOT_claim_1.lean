-- Prove2me | Theorems.hex_84.hex_5c.Thm_NoisyStorageOT_claim_1
-- name    : NoisyStorageOT.claim_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:15.136617+00:00
-- url     : https://prove2.me/theorems/845cc479-a3a5-5e52-9ea1-f5448a5fe0d0
-- title:
--   Claim 1 (corrected: Helstrom $\tfrac12$ in (B1)): $B(\alpha M_1+\beta M_2)=\alpha B(M_1)+\beta B(M_2)$
-- statement:
--   Let $r\in[0,1]$, let $M_1=\{F^1_k\}$ and $M_2=\{F^2_k\}$ be qubit measurements with finitely many outcomes, and let $\alpha,\beta\ge0$ with $\alpha+\beta=1$. Then, for $\alpha M_1+\beta M_2=\{\sqrt\alpha F^1_k\}\cup\{\sqrt\beta F^2_k\}$,
--   $$B(\alpha M_1+\beta M_2)=\alpha B(M_1)+\beta B(M_2).$$
--
--   Differences from the source:
--   - correction: Eq. (B1): $p_b=\sum_kp_{k|b}(\tfrac12+\tfrac14\|p_{0|kb}\mathcal N(\tilde\sigma^k_{0,b})-p_{1|kb}\mathcal N(\tilde\sigma^k_{1,b})\|_{tr})$ → $p^M_b$ = Bob's optimal success probability $=\sum_kp_{k|b}(\tfrac12+\tfrac12\|\cdots\|_{tr})$ (definition `succProb`); reason: Helstrom's formula has $\tfrac12$; with the printed $\tfrac14$ storing the qubit gives $(2+r)/4\neq(1+r)/2$, contradicting Theorem 2 (counterexample: $r=1$, $M=\{I\}$, printed value $3/4$, true value $1$)
--   - reading: depolarizing parameter $r$, range not restated → $0\le r\le1$; reason: standing assumption of the depolarizing example (p. 4): $\mathcal N(\rho)=r\rho+(1-r)I/2$ with $r\in[0,1]$
-- source:
--   Wehner, Schaffner, Terhal, Cryptography from Noisy Storage, arXiv:0711.2895v3, Claim 1 (proof of Theorem 2)

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_40.hex_39.Def_NoisyStorageOT_BB84
import Definitions.hex_9e.hex_4c.Def_NoisyStorageOT_Depolarizing
import Definitions.hex_d7.hex_03.Def_NoisyStorageOT_AppendixB

/-!
# NoisyStorageOT.claim_1

Wehner, Schaffner, Terhal, *Cryptography from Noisy Storage*, arXiv:0711.2895v3.

Claim 1 (Appendix B, p. 10).

"Claim 1 Let `M_1 = {F^1_k}` and `M_2 = {F^2_k}` be two measurements. Then
`B(αM_1 + βM_2) = αB(M_1) + βB(M_2)`, where `αM_1 + βM_2 := {√α F^1_k} ∪ {√β F^2_k}` for
`α, β ≥ 0` and `α + β = 1`."
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace NoisyStorageOT

theorem claim_1 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {K₁ K₂ : Type} [Fintype K₁] [DecidableEq K₁]
    [Fintype K₂] [DecidableEq K₂] (F₁ : K₁ → Matrix (Fin 2) (Fin 2) ℂ)
    (F₂ : K₂ → Matrix (Fin 2) (Fin 2) ℂ) (h₁ : IsMeas F₁) (h₂ : IsMeas F₂) (α β : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    Bval r (mixMeas α F₁ β F₂) = α * Bval r F₁ + β * Bval r F₂ := by sorry

end NoisyStorageOT
