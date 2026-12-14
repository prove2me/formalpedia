-- Prove2me | Theorems.hex_92.hex_fe.Thm_AtomicOrbitalSim_endmatter_pointwise_decay
-- name    : AtomicOrbitalSim.endmatter_pointwise_decay
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:29.393408+00:00
-- url     : https://prove2.me/theorems/92fef6f7-efec-5982-b19d-9a5d19b13a0d
-- title:
--   Pointwise decay of atomic orbitals (End Matter): $|\chi_{Ii}(r)|\le\beta e^{-\zeta|r-r_I|}$
-- statement:
--   Let $c\in\mathbb R^3$, $\beta,\zeta>0$, and let $f\in L^2(\mathbb R^3)$ be differentiable at every $r\ne c$ with $|\nabla f(r)|\le\beta\zeta e^{-\zeta|r-c|}$ (the exponential-decay property (2)). Then $|f(r)|\le\beta e^{-\zeta|r-c|}$ for every $r\in\mathbb R^3\setminus\{c\}$. In particular every function $\chi_{Ii}$ of an atomic-orbital set satisfies $|\chi_{Ii}(r)|\le\beta e^{-\zeta|r-r_I|}$ for $r\ne r_I$.
--
--   Differences from the source:
--   - generalization: a normalized function χ_Ii of an atomic-orbital set → any f ∈ L²(ℝ³) with the decay property (2) around a centre c; reason: the End Matter argument uses only (2) and that f → 0 at infinity, which follows from square integrability; χ_Ii with c = r_I is an instance
--   - reading: |χ_Ii(r)| ≤ β e^{−ζ|r−r_I|}, written without a domain → for every r ≠ c; reason: χ_Ii ∈ L² and (2) constrains f only off r_I, so the value at the single point r_I is not determined by the hypotheses; the End Matter ray integral is taken from r ≠ r_I
-- source:
--   Günther, Harrow, Sublinear-Depth Quantum Simulation of Electrons with Atomic Orbitals, arXiv:2610.00950v1, End Matter (pointwise decay), p. 2 and p. 7

import Mathlib
import Definitions.hex_c1.hex_6f.Def_AtomicOrbitalSim_Basic

set_option autoImplicit false

open MeasureTheory

namespace AtomicOrbitalSim

/-- Pointwise decay of atomic orbitals (arXiv:2610.00950v1, p. 2 and End Matter, p. 7). The
exponential-decay property (2) and square-integrability imply `|f(r)| ≤ β e^{−ζ|r − c|}` for every
`r ≠ c`: if `f ∈ L²(ℝ³)` is differentiable at every `r ≠ c` with `|∇f(r)| ≤ β ζ e^{−ζ|r − c|}`, then
`|f(r)| ≤ β e^{−ζ|r − c|}` for every `r ∈ ℝ³ \ {c}`. For an atomic orbital `χ_{Ii}` take `f = χ_{Ii}`,
`c = r_I` (normalization is not needed beyond `χ_{Ii} ∈ L²`). -/
theorem endmatter_pointwise_decay (c : E3) (β ζ : ℝ) (hβ : 0 < β) (hζ : 0 < ζ) (f : E3 → ℝ)
    (hf : MemLp f 2) (hdec : HasDecay f c β ζ) :
    ∀ x : E3, x ≠ c → |f x| ≤ β * Real.exp (-ζ * ‖x - c‖) := by sorry

end AtomicOrbitalSim
