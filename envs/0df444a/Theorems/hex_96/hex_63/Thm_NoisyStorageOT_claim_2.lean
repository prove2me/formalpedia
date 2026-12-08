-- Prove2me | Theorems.hex_96.hex_63.Thm_NoisyStorageOT_claim_2
-- name    : NoisyStorageOT.claim_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:23.404486+00:00
-- url     : https://prove2.me/theorems/96631de6-bd90-5232-8454-8624ac5c5662
-- title:
--   Claim 2 (corrected: Helstrom $\tfrac12$ in (B1)): $B(M)=B(gMg^\dagger)$ for $g\in G=\{I,X,Z,XZ\}$
-- statement:
--   Let $r\in[0,1]$ and let $M=\{F_k\}$ be a qubit measurement with finitely many outcomes. For every $g\in G=\{I,X,Z,XZ\}$, $B(M)=B(gMg^\dagger)$, where $gMg^\dagger=\{gF_kg^\dagger\}$.
--
--   Differences from the source:
--   - correction: Eq. (B1): $p_b=\sum_kp_{k|b}(\tfrac12+\tfrac14\|p_{0|kb}\mathcal N(\tilde\sigma^k_{0,b})-p_{1|kb}\mathcal N(\tilde\sigma^k_{1,b})\|_{tr})$ → $p^M_b$ = Bob's optimal success probability $=\sum_kp_{k|b}(\tfrac12+\tfrac12\|\cdots\|_{tr})$ (definition `succProb`); reason: Helstrom's formula has $\tfrac12$; with the printed $\tfrac14$ storing the qubit gives $(2+r)/4\neq(1+r)/2$, contradicting Theorem 2 (counterexample: $r=1$, $M=\{I\}$, printed value $3/4$, true value $1$)
--   - reading: depolarizing parameter $r$, range not restated → $0\le r\le1$; reason: standing assumption of the depolarizing example (p. 4): $\mathcal N(\rho)=r\rho+(1-r)I/2$ with $r\in[0,1]$
-- source:
--   Wehner, Schaffner, Terhal, Cryptography from Noisy Storage, arXiv:0711.2895v3, Claim 2 (proof of Theorem 2)

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_40.hex_39.Def_NoisyStorageOT_BB84
import Definitions.hex_9e.hex_4c.Def_NoisyStorageOT_Depolarizing
import Definitions.hex_d7.hex_03.Def_NoisyStorageOT_AppendixB

/-!
# NoisyStorageOT.claim_2

Wehner, Schaffner, Terhal, *Cryptography from Noisy Storage*, arXiv:0711.2895v3.

Claim 2 (Appendix B, p. 10).

"Claim 2 Let `M = {F_k}` and `G = {I, X, Z, XZ}`. Then for all `g ∈ G` we have `B(M) = B(gMg†)`."
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace NoisyStorageOT

theorem claim_2 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {K : Type} [Fintype K] [DecidableEq K]
    (F : K → Matrix (Fin 2) (Fin 2) ℂ) (hF : IsMeas F) (j : Fin 4) :
    Bval r F = Bval r (conjMeas (pauliG j) F) := by sorry

end NoisyStorageOT
