-- Prove2me | Theorems.hex_cd.hex_a2.Thm_OnlineSelfishLB_lqMech_polytime
-- name    : OnlineSelfishLB.lqMech_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:15:47.738536+00:00
-- url     : https://prove2.me/theorems/cda29e83-6c52-5cc4-b0ab-0f0f3a8ea16c
-- title:
--   The $\ell_q$ mechanism runs in polynomial expected time (rational $\gamma$)
-- statement:
--   Let $a\ge d\ge1$ be natural numbers, let $\gamma=a/d$, and let $\mathrm{top}$ be either flag. There are two programs $P_a,P_p$ of the log-cost rational RAM `BlottoFPTAS.Main.BitRAM` and constants $C_t,K$ such that they implement the mechanism family
--   $$F_m=\mathrm{lqMech}(a/d,\,d,\,\mathrm{top})$$
--   in the sense of `IsPolyTimeImpl`.
--
--   1. On the arrival of a job, $P_a$ reads the instance code. It outputs a machine whose law is the allocation of $F_m$, together with a rational fee whose mean is the Myerson fee.
--   2. After the last job, $P_p$ outputs $m$ rational payments whose means are the Archer–Tardos payments.
--   3. Both programs halt with probability one, every halting run outputs a well-formed answer, and the expected bit cost is at most $C_t(|\text{input}|+1)^K$.
--
--   Rounding the speeds to powers of $2^d$ makes every weight $\bar s_i^{\gamma}=2^{a\,e_i/d}$ a power of two with an integer exponent, so every quantity of the mechanism is rational. This is the polynomial-time part of Theorem 2 for rational $q$, where $\gamma=q/(q-1)$ is rational.
-- source:
--   Wang, Xu and Zhang, Online Selfish Load Balancing, arXiv:2412.20711v3, Theorem 2 (p. 17), Lemmas 11, 13-17 and Section B.3 (pp. 23-29); mechanism: platform definition OnlineSelfishLB_LqMech (variant of Algorithm 3).

import Mathlib
import Definitions.hex_0a.hex_e0.Def_OnlineSelfishLB_LqMech
import Definitions.hex_a1.hex_06.Def_OnlineSelfishLB_PolyTime

namespace OnlineSelfishLB

open BlottoFPTAS.Main.BitRAM

/-- For a rational exponent `γ = a/d ≥ 1` (with the rounding base `2^d`, so that every weight
`s̄^γ` is rational) and either flag, the mechanism `lqMech (a/d) d top` is implemented by two
programs of the log-cost rational RAM in polynomial expected bit time. -/
theorem lqMech_polytime :
    ∀ (a d : ℕ), 1 ≤ d → d ≤ a → ∀ top : Bool,
      ∃ (Pa Pp : Program) (Ct K : ℕ),
        IsPolyTimeImpl (fun m => lqMech ((a : ℝ) / d) d top m) Pa Pp Ct K := by sorry

end OnlineSelfishLB
