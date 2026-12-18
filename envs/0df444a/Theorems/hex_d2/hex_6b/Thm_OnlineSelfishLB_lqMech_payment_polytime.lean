-- Prove2me | Theorems.hex_d2.hex_6b.Thm_OnlineSelfishLB_lqMech_payment_polytime
-- name    : OnlineSelfishLB.lqMech_payment_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T02:28:49.269484+00:00
-- url     : https://prove2.me/theorems/d26bc48d-221d-5a05-b316-31b802736b41
-- title:
--   Polynomial-time payment program for the $\ell_q$ mechanism
-- statement:
--   Let $a\ge d\ge 1$ be natural numbers, let $\gamma=a/d$, and let $\mathrm{top}$ be either flag. Write $F_m=\mathrm{lqMech}(\gamma,d,\mathrm{top})$ for the $\ell_q$ mechanism on $m$ machines (speeds rounded to powers of $2^d$, weights $\bar s_i^{\gamma}$, certified-guess level allocation) with Archer–Tardos machine payments.
--
--   There are a program $P_p$ of the log-cost rational RAM and constants $C,K$ such that, for every $m\ge 1$, every number $n$ of jobs and all positive rational reports (speeds $b$, sizes $p_0,\dots,p_{n-1}$), on the input code $x=\mathrm{paymentCode}(m,n,b,p)$:
--
--   1. $P_p$ halts with probability one over the fair coins;
--   2. every halting run outputs the code of $m$ rational payments;
--   3. for every machine $i$, the realized payment to $i$ is integrable and its mean is the Archer–Tardos payment
--   $$P_i=c\,L_i(c)-\int_1^{c}L_i(u)\,du,\qquad c=1/b_i,$$
--   of $F_m$, where $L_i(u)$ is the expected load of machine $i$ when it reports speed $1/u$;
--   4. the expected bit cost satisfies
--   $$\mathbb E[\mathrm{bitCost}(P_p,x)]\le C\,(|x|+1)^K .$$
--
--   This is the payment half of the polynomial-time implementation of $F_m$ (the payment clause of `IsPolyTimeImpl`).
--
--   **Formalization Note** The constants $C,K$ may depend on $a$ and $d$ but not on $m$, $n$ or the reports. The cost model is the published `BlottoFPTAS.Main.BitRAM`.
-- source:
--   Wang, Xu and Zhang, Online Selfish Load Balancing, arXiv:2412.20711v3, Theorem 2 (p. 17), Section 4.3 (pp. 16-17) and Section B.3 (p. 29); mechanism: platform definition OnlineSelfishLB_LqMech (variant of Algorithm 3); cost model: platform definitions BlottoFPTAS_Main_BitRAM and OnlineSelfishLB_PolyTime.

import Mathlib
import Definitions.hex_0a.hex_e0.Def_OnlineSelfishLB_LqMech
import Definitions.hex_a1.hex_06.Def_OnlineSelfishLB_PolyTime

namespace OnlineSelfishLB

open BlottoFPTAS.Main.BitRAM MeasureTheory

/-- The payment clause of `IsPolyTimeImpl` for `lqMech (a/d) d top`: one program of the log-cost
rational RAM outputs `m` rational payments whose means are the Archer–Tardos payments, in
polynomial expected bit time. -/
theorem lqMech_payment_polytime :
    ∀ (a d : ℕ), 1 ≤ d → d ≤ a → ∀ top : Bool,
      ∃ (Pp : Program) (C K : ℕ), ∀ m : ℕ, 0 < m →
        ∀ (n : ℕ) (b : Fin m → ℚ) (p : Fin n → ℚ), (∀ i, 0 < b i) → (∀ j, 0 < p j) →
          (∀ᵐ ω ∂coinTape, Halts Pp (paymentCode m n b p) ω) ∧
          (∀ ω, Halts Pp (paymentCode m n b p) ω →
            (decodeAlloc m (output Pp (paymentCode m n b p) ω)).isSome) ∧
          (∀ i : Fin m,
            Integrable (fun ω => realizedPay m (output Pp (paymentCode m n b p) ω) i) coinTape ∧
            ∫ ω, realizedPay m (output Pp (paymentCode m n b p) ω) i ∂coinTape =
              (lqMech ((a : ℝ) / d) d top m).pay (fun i => (b i : ℝ)) n (fun j => (p j : ℝ)) i) ∧
          ∫⁻ ω, bitCostE Pp (paymentCode m n b p) ω ∂coinTape ≤
            (C : ENNReal) * (((paymentCode m n b p).length : ENNReal) + 1) ^ K := by sorry

end OnlineSelfishLB
