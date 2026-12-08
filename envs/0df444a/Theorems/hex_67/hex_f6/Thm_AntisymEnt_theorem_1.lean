-- Prove2me | Theorems.hex_67.hex_f6.Thm_AntisymEnt_theorem_1
-- name    : AntisymEnt.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:29.27401+00:00
-- url     : https://prove2.me/theorems/67f6264d-d54d-5f91-b48d-a4a3b116d1d7
-- title:
--   Theorem 1 — the distillable key of $\alpha_d$ is at most $\log_2\frac{d+2}{d}$ (even $d$), $\frac12\log_2\frac{d+3}{d-1}$ (odd $d$), which is $O(1/d)$
-- statement:
--   For every $d\ge2$, with
--   $$B(d)=\begin{cases}\log_2\frac{d+2}{d}&d\text{ even},\\[2pt]\frac12\log_2\frac{d+3}{d-1}&d\text{ odd},\end{cases}$$
--   the distillable key of Eq. (3) satisfies $K_D(\alpha_d)\le B(d)$, and $B(d)=O(1/d)$; explicitly $B(d)\le\frac{2\log_2e}{d-1}$. $K_D$ is the optimal rate $m/n$ of private states $\gamma_m$ (Definition 4, $m$ key bits, shields of any finite dimension) obtained from $\rho^{\otimes n}$ by LOCC within trace distance $\varepsilon$.
--
--   Differences from the source:
--   - reading: lim_{n→∞} in Eq. (3) → limsup_{n→∞} (K_D⁺); reason: the paper does not show that the limit exists; limsup is the larger value, so an upper bound on K_D⁺ is the strongest form of an upper bound on K_D
--   - encoding: lim_{ε→0} in Eq. (3) → infimum over ε > 0; reason: the inner quantity is non-decreasing in ε, so the limit is this infimum
--   - reading: LOCC maps implemented by "a multi-round protocol" of local operations and classical communication (p. 1) → finite-round LOCC: compositions of one-way rounds (a local instrument for one party in Kraus form, its outcome sent, a channel for the other party depending on it) through arbitrary finite intermediate systems; reason: the paper does not fix the number of rounds; every protocol it uses has finitely many rounds, and with the ε-slack of (2)-(3) the finite-round class gives the same rates as its closure
--   - reading: "= O(1/d)" (Eq. (6)) → the explicit bound B(d) ≤ 2 log₂ e/(d−1); reason: the paper gives this constant on p. 7 ("our bound gives E_sq(α_d) ≤ 2 log₂ e/(d−1) = O(1/d)"); an explicit constant is the precise form of the O-claim
--   - encoding: private states with shields A′B′ of unspecified size → shields of arbitrary finite dimensions Fin sa, Fin sb, existentially quantified; reason: Definition 4 puts no bound on the shields; the c^n bound in the proof of Lemma 5 is a proof device
--   - encoding: α_d for an unspecified d → d ≥ 2; reason: α_d = (2/(d(d−1)))P_∧ is defined (nonzero antisymmetric subspace) exactly for d ≥ 2; this only excludes undefined cases
--   - encoding: real-valued measures, possibly +∞ → values in [0, ∞] (ℝ≥0∞); real bounds enter through ENNReal.ofReal; reason: every real bound compared is nonnegative, so ofReal changes no value
-- source:
--   Christandl, Schuch, Winter, Entanglement of the Antisymmetric State, arXiv:0910.4151v5, Theorem 1, p. 3

import Mathlib
import Definitions.hex_ab.hex_b7.Def_AntisymEnt_Basic
import Definitions.hex_24.hex_97.Def_AntisymEnt_LOCC
import Definitions.hex_2c.hex_86.Def_AntisymEnt_Operational

open Matrix
open scoped ENNReal ComplexOrder

namespace AntisymEnt

/-- **Theorem 1** (arXiv:0910.4151v5, p. 3, Eq. (6)). For every `d ≥ 2`, the distillable key of
`α_d` is at most `B(d) = log₂((d+2)/d)` for even `d` and `½ log₂((d+3)/(d−1))` for odd `d`, and
`B(d) = O(1/d)` with the explicit constant of p. 7: `B(d) ≤ 2 log₂ e/(d−1)`. Here `K_D` is the
operational distillable key of Eq. (3) (finite-round LOCC, private states of Definition 4 with
arbitrary finite shields), in its `limsup`-in-`n` form `K_D⁺` (the larger reading), with the
`ε → 0` limit as the infimum over `ε > 0`. -/
theorem theorem_1 (d : ℕ) (hd : 2 ≤ d) :
    distKey (alphaState d) ≤
        ENNReal.ofReal (if Even d then Real.logb 2 (((d : ℝ) + 2) / d)
          else 1 / 2 * Real.logb 2 (((d : ℝ) + 3) / ((d : ℝ) - 1))) ∧
      (if Even d then Real.logb 2 (((d : ℝ) + 2) / d)
          else 1 / 2 * Real.logb 2 (((d : ℝ) + 3) / ((d : ℝ) - 1))) ≤
        2 * Real.logb 2 (Real.exp 1) / ((d : ℝ) - 1) := by sorry

end AntisymEnt
