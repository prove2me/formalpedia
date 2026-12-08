-- Prove2me | Theorems.hex_b1.hex_bd.Thm_TomamichelThesis_Smooth_theorem_5_12
-- name    : TomamichelThesis.Smooth.theorem_5_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T15:24:58.432482+00:00
-- url     : https://prove2.me/theorems/b1bd3eaa-0299-557a-af82-aa27c419e906
-- title:
--   Theorem 5.12 — the six chain rules (5.11)–(5.16) for smooth min- and max-entropies with corrections log(2/ε²) (corrected: Def. 5.2's inner H^ε read as H)
-- statement:
--   Let $\varepsilon>0$, $\varepsilon'\ge0$, $\varepsilon''\ge0$ and $\rho\in\mathcal S_\le(\mathcal H_{ABC})$, and write $L=\log(2/\varepsilon^2)$ (binary logarithm). Each of the following holds whenever its largest smoothing parameter (the one on the left-hand side) is below $\sqrt{\operatorname{tr}\rho}$:
--
--   * (5.11) $H^{\varepsilon+2\varepsilon'+\varepsilon''}_{\min}(AB|C)_\rho\ge H^{\varepsilon'}_{\min}(A|BC)_\rho+H^{\varepsilon''}_{\min}(B|C)_\rho-L$;
--   * (5.12) $H^{\varepsilon+\varepsilon'+2\varepsilon''}_{\max}(AB|C)_\rho\le H^{\varepsilon'}_{\max}(A|BC)_\rho+H^{\varepsilon''}_{\max}(B|C)_\rho+L$;
--   * (5.13) $H^{\varepsilon+3\varepsilon'+2\varepsilon''}_{\min}(A|BC)_\rho\ge H^{\varepsilon'}_{\min}(AB|C)_\rho-H^{\varepsilon''}_{\max}(B|C)_\rho-2L$;
--   * (5.14) $H^{2\varepsilon+\varepsilon'+2\varepsilon''}_{\max}(A|BC)_\rho\le H^{\varepsilon'}_{\max}(AB|C)_\rho-H^{\varepsilon''}_{\min}(B|C)_\rho+3L$;
--   * (5.15) $H^{2\varepsilon+\varepsilon'+2\varepsilon''}_{\min}(B|C)_\rho\ge H^{\varepsilon'}_{\min}(AB|C)_\rho-H^{\varepsilon''}_{\max}(A|BC)_\rho-3L$;
--   * (5.16) $H^{\varepsilon+3\varepsilon'+2\varepsilon''}_{\max}(B|C)_\rho\le H^{\varepsilon'}_{\max}(AB|C)_\rho-H^{\varepsilon''}_{\min}(A|BC)_\rho+2L$.
--
--   Differences from the source:
--   - correction: Definition 5.2 (p. 74): $H^\varepsilon_{\min}(A|B)_\rho:=\max_{\tilde\rho}H^\varepsilon_{\min}(A|B)_{\tilde\rho}$, $H^\varepsilon_{\max}(A|B)_\rho:=\min_{\tilde\rho}H^\varepsilon_{\max}(A|B)_{\tilde\rho}$ (smooth entropy inside its own definition) → `smoothHmin ε ρ = sSup (Hmin '' epsBall ε ρ)`, `smoothHmax ε ρ = sInf (Hmax '' epsBall ε ρ)` (non-smooth $H_{\min}$, $H_{\max}$ inside); reason: typo: the printed definition is circular; the text right after it (p. 74, PDF 80) says 'there exists a state $\tilde\rho_{AB}\in B^\varepsilon(\rho_{AB})$ such that $H^\varepsilon_{\min}(A|B)_\rho=H_{\min}(A|B)_{\tilde\rho}$' and 'we recover the non-smooth min-entropy in the limit $\varepsilon=0$'; every proof of the chapter (e.g. Theorem 5.7, p. 79) uses this reading. Excludes nothing
--   - encoding: $\varepsilon>0,\varepsilon',\varepsilon''\ge0$ under the chapter's standing assumption that every smoothing parameter is below $\sqrt{\operatorname{tr}\rho}$ → each of the six inequalities is an implication from `(its left-hand smoothing parameter) < √tr ρ`; the right-hand parameters $\varepsilon',\varepsilon''$ are then smaller, and all marginals have trace $\operatorname{tr}\rho$; reason: standing assumption of Section 5.2.1 (p. 73): the ε-ball, and so every smooth entropy, is defined only for $0\le\varepsilon<\sqrt{\operatorname{tr}\rho}$ (Definition 5.1); the hypothesis only excludes cases where the source's quantity is undefined
--   - encoding: max / min over the compact $\varepsilon$-ball → real `sSup` / `sInf` of the image of the ball; reason: the ball is nonempty (it contains the state) and compact and the entropies are continuous and bounded on it under the stated hypotheses (Property i, p. 73), so the supremum and infimum are the attained maximum and minimum
--   - encoding: finite-dimensional Hilbert spaces and operators on them; CPMs → `Matrix n n ℂ` over finite index types, multipartite systems as product index types (Kronecker order), operator inequality $X\le Y$ as `(Y - X).PosSemidef`, partial traces `WildeQIT.partialTraceRight`/`partialTraceLeft`; a CPM as a finite Kraus family $E[X]=\sum_k E_kXE_k^\dagger$; reason: Lean convention; every CPM between finite-dimensional spaces has a Kraus representation (Lemma 2.3, p. 33) and conversely; same instances
-- source:
--   M. Tomamichel, A Framework for Non-Asymptotic Quantum Information Theory, arXiv:1203.2142v2, Theorem 5.12, p. 85

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_9d.hex_1f.Def_TomamichelThesis_Smooth_Operators
import Definitions.hex_a8.hex_ee.Def_TomamichelThesis_Smooth_Entropies

open Matrix
open scoped Kronecker ComplexOrder

namespace TomamichelThesis.Smooth

/-- **Theorem 5.12** (chain rules, quoted from [Vit11]), arXiv:1203.2142v2, pp. 85–86. Let
`ε > 0`, `ε′ ≥ 0`, `ε″ ≥ 0` and `ρ ∈ S≤(H_ABC)` (given with the grouping `(AB)C`; `assocABC ρ`
is `ρ` grouped as `A(BC)` and `margBC ρ = ρ_BC`). Each chain rule holds whenever its largest
smoothing parameter is below `√tr ρ` (standing assumption of Section 5.2.1, p. 73; all marginals
have trace `tr ρ`). With `L = log (2/ε²)` (binary logarithm):
* (5.11) `H^{ε+2ε′+ε″}_min(AB|C) ≥ H^{ε′}_min(A|BC) + H^{ε″}_min(B|C) − L`;
* (5.12) `H^{ε+ε′+2ε″}_max(AB|C) ≤ H^{ε′}_max(A|BC) + H^{ε″}_max(B|C) + L`;
* (5.13) `H^{ε+3ε′+2ε″}_min(A|BC) ≥ H^{ε′}_min(AB|C) − H^{ε″}_max(B|C) − 2L`;
* (5.14) `H^{2ε+ε′+2ε″}_max(A|BC) ≤ H^{ε′}_max(AB|C) − H^{ε″}_min(B|C) + 3L`;
* (5.15) `H^{2ε+ε′+2ε″}_min(B|C) ≥ H^{ε′}_min(AB|C) − H^{ε″}_max(A|BC) − 3L`;
* (5.16) `H^{ε+3ε′+2ε″}_max(B|C) ≤ H^{ε′}_max(AB|C) − H^{ε″}_min(A|BC) + 2L`. -/
theorem theorem_5_12 {a b c : Type} [Fintype a] [Fintype b] [Fintype c]
    [DecidableEq a] [DecidableEq b] [DecidableEq c]
    (ε ε' ε'' : ℝ) (hε : 0 < ε) (hε' : 0 ≤ ε') (hε'' : 0 ≤ ε'')
    (ρ : Matrix ((a × b) × c) ((a × b) × c) ℂ) (hρ : TomamichelThesis.MinMax.IsSubnormalized ρ) :
    (ε + 2 * ε' + ε'' < Real.sqrt ρ.trace.re →
      smoothHmin (ε + 2 * ε' + ε'') ρ ≥
        smoothHmin ε' (assocABC ρ) + smoothHmin ε'' (margBC ρ) - Real.logb 2 (2 / ε ^ 2)) ∧
    (ε + ε' + 2 * ε'' < Real.sqrt ρ.trace.re →
      smoothHmax (ε + ε' + 2 * ε'') ρ ≤
        smoothHmax ε' (assocABC ρ) + smoothHmax ε'' (margBC ρ) + Real.logb 2 (2 / ε ^ 2)) ∧
    (ε + 3 * ε' + 2 * ε'' < Real.sqrt ρ.trace.re →
      smoothHmin (ε + 3 * ε' + 2 * ε'') (assocABC ρ) ≥
        smoothHmin ε' ρ - smoothHmax ε'' (margBC ρ) - 2 * Real.logb 2 (2 / ε ^ 2)) ∧
    (2 * ε + ε' + 2 * ε'' < Real.sqrt ρ.trace.re →
      smoothHmax (2 * ε + ε' + 2 * ε'') (assocABC ρ) ≤
        smoothHmax ε' ρ - smoothHmin ε'' (margBC ρ) + 3 * Real.logb 2 (2 / ε ^ 2)) ∧
    (2 * ε + ε' + 2 * ε'' < Real.sqrt ρ.trace.re →
      smoothHmin (2 * ε + ε' + 2 * ε'') (margBC ρ) ≥
        smoothHmin ε' ρ - smoothHmax ε'' (assocABC ρ) - 3 * Real.logb 2 (2 / ε ^ 2)) ∧
    (ε + 3 * ε' + 2 * ε'' < Real.sqrt ρ.trace.re →
      smoothHmax (ε + 3 * ε' + 2 * ε'') (margBC ρ) ≤
        smoothHmax ε' ρ - smoothHmin ε'' (assocABC ρ) + 2 * Real.logb 2 (2 / ε ^ 2)) := by sorry

end TomamichelThesis.Smooth
