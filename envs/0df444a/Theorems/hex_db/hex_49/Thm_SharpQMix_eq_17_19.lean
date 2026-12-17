-- Prove2me | Theorems.hex_db.hex_49.Thm_SharpQMix_eq_17_19
-- name    : SharpQMix.eq_17_19
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:43:35.212701+00:00
-- url     : https://prove2.me/theorems/db492da8-5e15-537e-857d-6ad1ef8db713
-- title:
--   Eqs. (17)–(19) — the family $A_\varepsilon\le B_\varepsilon$: exact trace norm (18) and $\|[A_\varepsilon,\log B_\varepsilon]\|_1/h_2(\varepsilon)\to1$
-- statement:
--   For $0<\varepsilon<2/3$ let $B_\varepsilon,v_\varepsilon,A_\varepsilon,s_\varepsilon$ be as in (17). Then for every such $\varepsilon$:
--
--   1. $s_\varepsilon\in(0,1)$, $0\le A_\varepsilon\le B_\varepsilon$, $\operatorname{Tr}B_\varepsilon=1$ and $\operatorname{Tr}A_\varepsilon=\langle v_\varepsilon,B_\varepsilon v_\varepsilon\rangle=\varepsilon$;
--   2. $[A_\varepsilon,\log B_\varepsilon]$ has zero diagonal, and its trace norm is $2|(A_\varepsilon)_{12}|\log\frac{2-\varepsilon}{\varepsilon}$, explicitly
--   $$
--   \|[A_\varepsilon,\log B_\varepsilon]\|_1=\frac{\varepsilon\sqrt{(2-\varepsilon)(2-3\varepsilon)}}{2(1-\varepsilon)}\log\frac{2-\varepsilon}{\varepsilon};\qquad(18)
--   $$
--   3. $\rho_\varepsilon=\frac1\varepsilon A_\varepsilon$ and $\sigma_\varepsilon=\frac{1}{1-\varepsilon}(B_\varepsilon-A_\varepsilon)$ are pure states.
--
--   Moreover, as $\varepsilon\to0^+$, both (18) and $h_2(\varepsilon)$ are asymptotic to $\varepsilon\log(1/\varepsilon)$, and
--
--   $$
--   \lim_{\varepsilon\to0}\frac{\|[A_\varepsilon,\log B_\varepsilon]\|_1}{h_2(\varepsilon)}=1.\qquad(19)
--   $$
--
--   Hence no constant below $1$ can hold universally in (6).
--
--   Differences from the source:
--   - encoding: pure state → density matrix of rank one; reason: a density matrix is pure exactly when it has rank one
--   - encoding: 'asymptotic to $\varepsilon\log(1/\varepsilon)$' and $\lim_{\varepsilon\to0}$ → the ratios tend to $1$ as $\varepsilon\to0^+$ (`𝓝[>] 0`); reason: the family is defined only for $\varepsilon>0$
--   - encoding: $B_\varepsilon^{1/2}$ → $\operatorname{diag}(\sqrt{1-\varepsilon/2},\sqrt{\varepsilon/2})$; reason: the positive square root of the diagonal $B_\varepsilon$
--   - encoding: trace norm $\|\cdot\|_1$ of a matrix → the published `WildeQIT.traceNorm` $\operatorname{Re}\operatorname{Tr}\sqrt{X^*X}$; reason: it is the sum of the singular values; same value on every matrix
-- source:
--   A. Stottmeister, Sharp Quantum Entropy Mixing Rates and the Operator Layer Cake Theorem, arXiv:2609.39814v1, Eqs. (17)–(19) (optimality family), p. 2 (PDF p. 2)

import Mathlib
import Definitions.hex_a1.hex_b3.Def_SharpQMix_Matrix
import Definitions.hex_9f.hex_09.Def_SharpQMix_Family17
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm

open Matrix Filter Topology
open scoped ComplexOrder

namespace SharpQMix

/-- **Eqs. (17)–(19)** (arXiv:2609.39814v1, pp. 2–3), the optimality family. For every
`0 < ε < 2/3`: `s_ε ∈ (0, 1)`; `0 ≤ A_ε ≤ B_ε`; `Tr B_ε = 1`; `Tr A_ε = ⟨v_ε, B_ε v_ε⟩ = ε`; the
commutator `[A_ε, log B_ε]` has zero diagonal and trace norm `2 |(A_ε)₁₂| log((2 − ε)/ε)`, explicitly
`ε √((2 − ε)(2 − 3ε)) / (2(1 − ε)) · log((2 − ε)/ε)` (18); and `ρ_ε = A_ε / ε`,
`σ_ε = (B_ε − A_ε)/(1 − ε)` are pure states (rank-one density matrices). As `ε → 0⁺`, both (18) and
`h₂(ε)` are asymptotic to `ε log(1/ε)`, and `‖[A_ε, log B_ε]‖₁ / h₂(ε) → 1` (19). -/
theorem eq_17_19 :
    (∀ ε : ℝ, 0 < ε → ε < 2 / 3 →
      sEps ε ∈ Set.Ioo 0 1 ∧
      (Aeps ε).PosSemidef ∧ (Beps ε - Aeps ε).PosSemidef ∧
      (Beps ε).trace = 1 ∧
      (Aeps ε).trace = (ε : ℂ) ∧ star (veps ε) ⬝ᵥ (Beps ε *ᵥ veps ε) = (ε : ℂ) ∧
      comm (Aeps ε) (matLog (Beps ε)) 0 0 = 0 ∧ comm (Aeps ε) (matLog (Beps ε)) 1 1 = 0 ∧
      WildeQIT.traceNorm (comm (Aeps ε) (matLog (Beps ε))) =
        2 * ‖Aeps ε 0 1‖ * Real.log ((2 - ε) / ε) ∧
      WildeQIT.traceNorm (comm (Aeps ε) (matLog (Beps ε))) =
        ε * Real.sqrt ((2 - ε) * (2 - 3 * ε)) / (2 * (1 - ε)) * Real.log ((2 - ε) / ε) ∧
      IsDensity (((ε⁻¹ : ℝ) : ℂ) • Aeps ε) ∧ (((ε⁻¹ : ℝ) : ℂ) • Aeps ε).rank = 1 ∧
      IsDensity ((((1 - ε)⁻¹ : ℝ) : ℂ) • (Beps ε - Aeps ε)) ∧
        ((((1 - ε)⁻¹ : ℝ) : ℂ) • (Beps ε - Aeps ε)).rank = 1) ∧
    Tendsto (fun ε : ℝ => WildeQIT.traceNorm (comm (Aeps ε) (matLog (Beps ε))) /
        (ε * Real.log (1 / ε))) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun ε : ℝ => Real.binEntropy ε / (ε * Real.log (1 / ε))) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun ε : ℝ => WildeQIT.traceNorm (comm (Aeps ε) (matLog (Beps ε))) /
        Real.binEntropy ε) (𝓝[>] 0) (𝓝 1) := by sorry

end SharpQMix
