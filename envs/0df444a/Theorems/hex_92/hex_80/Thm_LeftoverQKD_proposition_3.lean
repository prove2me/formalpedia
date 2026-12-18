-- Prove2me | Theorems.hex_92.hex_80.Thm_LeftoverQKD_proposition_3
-- name    : LeftoverQKD.proposition_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:59.646884+00:00
-- url     : https://prove2.me/theorems/928072e6-6349-5c72-b238-0bb3c76cca02
-- title:
--   Proposition 3 — $\inf_{\sigma_E}D^{\varepsilon^2,\mathbb M}_2(\rho_{XE}\|I_X\otimes\sigma_E)\le-H^\varepsilon_{\min}(X|E)_\rho+\log_2\kappa(\varepsilon)$
-- statement:
--   Let $\rho_{XE}$ be a subnormalised classical–quantum state (finite-dimensional) and $0\le\varepsilon<\sqrt{\operatorname{Tr}\rho}$. Then
--
--   1. (A10) $\displaystyle\inf_{\sigma_E\in\mathcal S(E)}D^{\varepsilon^2,\mathbb M}_2(\rho_{XE}\|I_X\otimes\sigma_E)\le-H^\varepsilon_{\min}(X|E)_\rho+\log_2\kappa(\varepsilon)$, where $\mathcal S(E)$ is the set of normalised states on $E$;
--   2. $\kappa(\varepsilon)\le4/3$ (A11);
--   3. the additive correction tends to zero: $\log_2\kappa(\delta)\to0$ as $\delta\to0^+$.
--
--   Differences from the source:
--   - encoding: a finite-dimensional subnormalised CQ state $\rho_{XE}=\sum_x|x\rangle\langle x|\otimes\rho^x_E$ → its blocks `ρ : X → Matrix E E ℂ` (finite types), each positive semidefinite, with $\operatorname{Tr}\rho_{XE}\le1$; the operator is `cqOp ρ`; reason: the same objects; the smoothing in $H^\varepsilon_{\min}$ still ranges over all (not only CQ) subnormalised $\rho'_{XE}$, as in (A4)
--   - reading: (A11) prints '$1/\sqrt3<\varepsilon<1\ \le\ 4/3$' → a separate clause $\kappa(\varepsilon)\le4/3$; reason: on the page the '$\le 4/3$' stands outside the case brace and bounds $\kappa$ (cf. (11), p. 9, and Theorem 1); it is not a condition on $\varepsilon$
--   - reading: 'a subnormalised classical–quantum state' → finite types $X$, $E$; reason: finite dimension is the paper's standing setting (Theorem 1, Proposition 7, the finite indexed family of App. A.1)
--   - encoding: real-valued $D^{\varepsilon^2,\mathbb M}_2$ and $H^\varepsilon_{\min}$; 'tends to zero as $\varepsilon\to0$' → `EReal`-valued divergence and entropy (infimum and sum in `EReal`); `Tendsto (fun δ => logb 2 (kappa δ)) (𝓝[≥] 0) (𝓝 0)`; reason: the quantities may be infinite in general; $\kappa$ is defined for $\varepsilon\ge0$, so the limit is one-sided
-- source:
--   Tan, Regula, Tomamichel, Making the most of leftovers: Improved privacy amplification for quantum key distribution, arXiv:2609.38306v1, Proposition 3, p. 16

import Mathlib
import Definitions.hex_58.hex_7a.Def_LeftoverQKD_Basic
import Definitions.hex_4b.hex_6c.Def_LeftoverQKD_Hashing
import Definitions.hex_68.hex_27.Def_LeftoverQKD_Divergence

open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

set_option autoImplicit false

namespace LeftoverQKD

/-- **Proposition 3** (Comparison with smooth min-entropy; arXiv:2609.38306v1, p. 16). Let `ρ_XE`
be a subnormalised classical–quantum state (finite-dimensional) and `0 ≤ ε < √Tr ρ`. Then

(i) `inf_{σ_E ∈ S(E)} D^{ε²,M}_2(ρ_XE ‖ I_X ⊗ σ_E) ≤ −H^ε_min(X|E)_ρ + log₂ κ(ε)` (A10), the
infimum over normalised states `σ_E`;

(ii) `κ(ε) ≤ 4/3` (A11);

(iii) the additive correction tends to zero: `log₂ κ(ε) → 0` as `ε → 0⁺`. -/
theorem proposition_3 {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    (ρ : X → Matrix E E ℂ) (hρ : IsSubnormCQ ρ) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ε < Real.sqrt (cqOp ρ).trace.re) :
    (⨅ (σE : Matrix E E ℂ) (_ : IsState σE),
        measCollDiv (ε ^ 2) (cqOp ρ) ((1 : Matrix X X ℂ) ⊗ₖ σE)) ≤
      -smoothHmin ε (cqOp ρ) + ((Real.logb 2 (kappa ε) : ℝ) : EReal) ∧
    kappa ε ≤ 4 / 3 ∧
    Tendsto (fun δ : ℝ => Real.logb 2 (kappa δ)) (𝓝[≥] 0) (𝓝 0) := by sorry

end LeftoverQKD
