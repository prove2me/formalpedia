-- Prove2me | Theorems.hex_a2.hex_1f.Thm_MultidimBFM_theorem_3_3
-- name    : MultidimBFM.theorem_3_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:24:11.340554+00:00
-- url     : https://prove2.me/theorems/a21f27b8-6999-5594-8025-ff566e7f1991
-- title:
--   Theorem 3.3 — [21]: under no-overbidding, ratio n (deterministic) and Ω(log n) (in expectation) for v ≡ |S|, B = n
-- statement:
--   Let $v(S)=|S|$ and $B=n=|U|$ (one player owns all items), and let the cost class be all additive cost functions with $c(\{e\})\le B$ (no-overbidding).
--   (a) Every deterministic budget-feasible mechanism obtains value at most $\mathrm{OPT}_{Alg}(v,B,c)/n$ on some such $c$.
--   (b) There is $C>0$ such that for every $n\ge1$ every budget-feasible-in-expectation mechanism obtains expected value at most $C\cdot\mathrm{OPT}_{Alg}(v,B,c)/(1+\log n)$ on some such $c$.
--
--   Differences from the source:
--   - reading: players unspecified → a single player owning all n items; reason: the proof’s instance and the remark after the theorem ("obtained on instances involving a single player"; [21]’s single-dimensional LOS setting)
--   - encoding: even assuming no-overbidding → the class is the additive cost functions with c({e}) ≤ B; reason: the lower bound holds for mechanisms that only need to be budget feasible on these inputs
--   - encoding: OPT_Alg/O(log n) → ∃ C > 0 before n: value ≤ C · OPT_Alg/(1 + log n); reason: O(·) with an absolute constant; 1 + log n avoids log 1 = 0 at n = 1
--   - encoding: budget-feasible-in-expectation mechanism → LotteryMech with IsBFInExpectation; reason: without loss of generality
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Theorem 3.3, pp. 14–15, PDF 15–16

import Mathlib
import Definitions.hex_cb.hex_6a.Def_MultidimBFM_Mechanism

namespace MultidimBFM

/-- **Theorem 3.3** ([21]; Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible
Mechanism Design, arXiv:2508.09367v3, Theorem 3.3, pp. 14–15, PDF 15–16). Let `v(e) = 1` for all
`e ∈ U` and `B = n = |U|`. (a) If `M` is a deterministic budget-feasible mechanism, then, even
assuming no-overbidding, some additive cost function `c` has `v(f(c)) ≤ OPT_Alg(v, B, c)/n`.
(b) If `M` is budget feasible in expectation, then, even assuming no-overbidding, some additive
`c` gives value at most `OPT_Alg(v, B, c)/O(log n)`.

**Formalization Note.** One player owns all items (the single-player instance of the proof and of
the remark after the theorem; [21]'s single-dimensional LOS setting). The class is all additive
cost functions with `c({e}) ≤ B` (no-overbidding). `v(S) = |S|`. Part (b): a constant `Cst` chosen
before `n` with value `≤ Cst · OPT_Alg/(1 + log n)` (`1 + log` handles `n = 1`). -/
theorem theorem_3_3 :
    (∀ n : ℕ, 0 < n → ∀ M : DetMech n 1,
      M.IsBF (fun _ => 0) (fun i => {c ∈ additiveCostClass (fun _ : Fin n => (0 : Fin 1)) i |
          ∀ e, c {e} ≤ n}) n →
        ∃ c, InClass (fun i => {c ∈ additiveCostClass (fun _ : Fin n => (0 : Fin 1)) i |
            ∀ e, c {e} ≤ n}) c ∧
          ((M.alloc c).card : ℝ) ≤
            optAlg (fun _ => 0) (fun S => (S.card : ℝ)) n c / n) ∧
    (∃ Cst : ℝ, 0 < Cst ∧ ∀ n : ℕ, 0 < n → ∀ M : LotteryMech n 1,
      M.IsBFInExpectation (fun _ => 0) (fun i => {c ∈ additiveCostClass
          (fun _ : Fin n => (0 : Fin 1)) i | ∀ e, c {e} ≤ n}) n →
        ∃ c, InClass (fun i => {c ∈ additiveCostClass (fun _ : Fin n => (0 : Fin 1)) i |
            ∀ e, c {e} ≤ n}) c ∧
          M.expValue (fun S => (S.card : ℝ)) c ≤
            Cst * optAlg (fun _ => 0) (fun S => (S.card : ℝ)) n c / (1 + Real.log n)) := by sorry

end MultidimBFM
