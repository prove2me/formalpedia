-- Prove2me | Theorems.hex_73.hex_bb.Thm_FBConverseQC_eq_134
-- name    : FBConverseQC.eq_134
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:27:10.373287+00:00
-- url     : https://prove2.me/theorems/73bbdb7c-3e31-5823-8a14-3ffdb70720c7
-- title:
--   Eq. (134): $D^{\mathbf{ALL}}_\epsilon(\rho_0\|\rho_1)\le(D(\rho_0\|\rho_1)+h(\epsilon))/(1-\epsilon)$
-- statement:
--   For states $\rho_0,\rho_1$ of a finite system and $\epsilon\in[0,1)$,
--   $$(1-\epsilon)\,D^{\mathbf{ALL}}_\epsilon(\rho_0\|\rho_1)\le D(\rho_0\|\rho_1)+h(\epsilon),$$
--   in the extended reals, where $D^{\mathbf{ALL}}_\epsilon=-\log\beta^{\mathbf{ALL}}_\epsilon$ ($+\infty$ at $\beta=0$), $D$ is the quantum relative entropy ($+\infty$ unless $\mathrm{supp}\,\rho_0\subseteq\mathrm{supp}\,\rho_1$; the published `WildeQIT.QMemory.qRelEntropy`) and $h$ the binary entropy, all in bits. This is (134), $D^{\mathbf{ALL}}_\epsilon\le(D+h(\epsilon))/(1-\epsilon)$.
--
--   Differences from the source:
--   - encoding: D^ALL_ϵ(ρ0‖ρ1) ≤ (D(ρ0‖ρ1) + h(ϵ))/(1 − ϵ) → (1 − ϵ) · D^ALL_ϵ(ρ0‖ρ1) ≤ D(ρ0‖ρ1) + h(ϵ) in EReal; reason: 1 − ϵ > 0; multiplying out avoids EReal division; −log 0 = +∞ and D = +∞ are kept as in the paper
--   - encoding: log with no printed base → base 2 for D, h and −log β; reason: a common base; the inequality is base-invariant
--   - reading: ϵ (with division by 1 − ϵ) → ϵ ∈ [0,1); reason: the expression is defined only for ϵ < 1
-- source:
--   Matthews, Wehner, Finite blocklength converse bounds for quantum channels, arXiv:1210.4722v2, Eq. (134) (Section V D), p. 11

import Mathlib
import Definitions.hex_12.hex_d4.Def_FBConverseQC_HypothesisTesting
import Definitions.hex_8f.hex_3c.Def_WildeQIT_QMemory_qRelEntropy

open Matrix
open scoped ComplexOrder Kronecker

namespace FBConverseQC

/-- arXiv:1210.4722v2, Section V D, Eq. (134), p. 11: for states `ρ0, ρ1` and `ϵ ∈ [0,1)`,
`D^ALL_ϵ(ρ0‖ρ1) ≤ (D(ρ0‖ρ1) + h(ϵ))/(1 − ϵ)`, with `D` the quantum relative entropy (`+∞` off support;
the published `WildeQIT.QMemory.qRelEntropy`, base 2) and `h` the binary entropy (base 2); written
after multiplying by `1 − ϵ > 0`, in `EReal`. -/
theorem eq_134 {s : Type} [Fintype s] [DecidableEq s] (ρ0 ρ1 : Matrix s s ℂ) (h0 : IsState ρ0)
    (h1 : IsState ρ1) (ϵ : ℝ) (hϵ0 : 0 ≤ ϵ) (hϵ1 : ϵ < 1) :
    ((1 - ϵ : ℝ) : EReal) * negLog2 (betaALL ϵ ρ0 ρ1) ≤
      WildeQIT.QMemory.qRelEntropy ρ0 ρ1 + ((binEnt ϵ : ℝ) : EReal) := by sorry

end FBConverseQC
