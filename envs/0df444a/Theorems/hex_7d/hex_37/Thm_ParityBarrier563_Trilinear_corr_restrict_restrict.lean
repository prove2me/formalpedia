-- Prove2me | Theorems.hex_7d.hex_37.Thm_ParityBarrier563_Trilinear_corr_restrict_restrict
-- name    : ParityBarrier563.Trilinear.corr_restrict_restrict
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:58:47.48566+00:00
-- url     : https://prove2.me/theorems/7d37f3dc-6bf9-43c2-8a54-b0dd8a8e76d3
-- title:
--   CNF correlation of a doubly restricted function equals that of the composed restriction
-- statement:
--   Let $V$ be a finite set of variables, $b\in\mathbb N$, $\psi:\{0,1\}^V\to\mathbb R$, $\varphi$ a restriction of $V$ and $\rho$ a restriction of $\mathrm{live}(\varphi)$. Then
--
--   $$\operatorname{corr}_b\bigl((\psi_\varphi)_\rho\bigr)=\operatorname{corr}_b\bigl(\psi_{\varphi\rho}\bigr).$$
--
--   Both functions are the same function up to the canonical identification $\mathrm{live}(\rho)\cong\mathrm{live}(\varphi\rho)$ of their variable sets, and $\operatorname{corr}_b$ is invariant under renaming variables.
--
--   **Formalization Note** The two restricted functions live on different finite types (a subtype of a subtype versus a subtype), so the equality is stated for the correlation values.
-- source:
--   Chukhin, Li, Mihajlin, Zhong, Breaking the Parity Barrier for Constant-Depth Circuits, STOC 2027 submission #563, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/563.pdf, §5.1, proof of Lemma 5.5, p.18

import Mathlib
import Definitions.hex_2d.hex_73.Def_ParityBarrier563_Trilinear_Correlation
import Definitions.hex_e7.hex_21.Def_ParityBarrier563_Trilinear_Restriction

set_option autoImplicit false

namespace ParityBarrier563.Trilinear

theorem corr_restrict_restrict (V : Type) [Fintype V] [DecidableEq V] (b : ℕ) (ψ : RealFn V)
    (φ : Restriction V) (ρ : Restriction (Live φ)) :
    corr b (restrict ρ (restrict φ ψ)) = corr b (restrict (compose φ ρ) ψ) := by sorry

end ParityBarrier563.Trilinear
