-- Prove2me | Theorems.hex_bc.hex_86.Thm_LindbladStructLearn_Gibbs_alg18g_correct
-- name    : LindbladStructLearn.Gibbs.alg18g_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:18:09.442395+00:00
-- url     : https://prove2.me/theorems/bc862a58-a965-5c0a-b928-5f4fbe91cee7
-- title:
--   Algorithm 5 with truncated cluster expansions converges (Theorem 5.18 core)
-- statement:
--   Let $H=i\sum_P\lambda_PP$ be $k$-local with $|\lambda_P|\le1$ and degree at most $d$, and $0<\beta\le1/(1000e^6(2kd+1)^8)$. Suppose the estimates satisfy $|\hat y_P-E_P(\lambda)|\le\beta\varepsilon/40$ for all $P$ (where $E_P(\lambda)=\mathrm{tr}(\sigma_P\rho_\beta)$), and the truncation order $m$ satisfies `truncOK`. Then Algorithm 5 with the gated estimate $\hat F_P(x)=(T_m(x)_P-\hat y_P)/(-i\beta)$ satisfies
--   $$\big\|x^{(T)}-\lambda\big\|_\infty\le\varepsilon,\qquad T=\lceil\log_2(1/\varepsilon)\rceil.$$
--   This is the content of the proof of Theorem 5.18 via Theorem 5.11, with the Jacobian bound (Lemma 5.19) and the truncation error controlled analytically.
--
--   **Formalization Note** This is an auxiliary lemma in the machine-level verification of the learner `prog18 k` of Supplement Theorem 5.18, defined in `Definitions.Def_LindbladStructLearn_Learner18` (which builds on `Learner13` and `Learner55`). States are configurations `MState` of the learner's machine (pointer registers `ptrs`, real registers `regs`, real memory `mem`, integer memory `intMem`). `Runs st s Q c` means that the structured statement `st`, run from `s`, terminates within `c` steps in a state satisfying `Q`; `DetRun P m s u` means that program `P` moves deterministically from `s` to `u` in `m` steps.
-- source:
--   Lewis–Tang–Wright, Learning the structure of open quantum systems, arXiv:2606.30358, Supplement Theorem 5.18 and its proof (Section 5.5, Lemma 5.19, eqs. (5.190)–(5.199)), Algorithm 5 (p.46), Theorem 5.11: machine-level verification of the Gibbs-state learner

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18

open scoped ComplexOrder BigOperators Matrix ENNReal NNReal

namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513 LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
theorem alg18g_correct {n : ℕ} {k : ℕ} (hk : 1 ≤ k) (d : ℕ) (β : ℝ) (hβ0 : 0 < β)
    (hβ : β ≤ 1 / (1000 * Real.exp 6 * (2 * (k : ℝ) * d + 1) ^ 8)) (ε : ℝ) (hε : 0 < ε)
    (lam : HIdx n k → ℂ) (hinf : ∀ P, ‖lam P‖ ≤ 1) (hdeg : deg (hamVec lam) ≤ d)
    (yhat : HIdx n k → ℂ) (hy : ∀ P, ‖yhat P - Ex β lam P‖ ≤ β * ε / 40) (m : ℕ) (hm : truncOK k d β ε m) :
    ‖alg5Iter (Fhg d β m yhat) ⌈Real.logb 2 (1 / ε)⌉₊ - lam‖ ≤ ε := by sorry
end LindbladStructLearn.Gibbs
