-- Prove2me | Theorems.hex_6e.hex_eb.Thm_IndistCorr_eq_18_pfaffian
-- name    : IndistCorr.eq_18_pfaffian
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:21.047662+00:00
-- url     : https://prove2.me/theorems/6eeb29c0-9759-54f2-8ebf-2855a0036acf
-- title:
--   Eq. (18): $\det w=\big(\frac1{2^KK!}\sum\varepsilon_{i_1\dots i_{2K}}w_{i_1i_2}\cdots w_{i_{2K-1}i_{2K}}\big)^2$ for antisymmetric $w$
-- statement:
--   For every antisymmetric complex $(2K)\times(2K)$ matrix $w$,
--   $$\det w=\Big(\frac1{2^KK!}\sum_{i_1,\dots,i_{2K}=1}^{2K}\varepsilon_{i_1\dots i_{2K}}w_{i_1i_2}\cdots w_{i_{2K-1}i_{2K}}\Big)^2.\qquad(18)$$
--
--   Differences from the source:
--   - encoding: single-particle labels 1, …, n → Fin n labels 0, …, n−1; ε = levi; reason: Lean convention; same instances
-- source:
--   K. Eckert, J. Schliemann, D. Bruß, M. Lewenstein, Quantum Correlations in Systems of Indistinguishable Particles, arXiv:quant-ph/0203060v1, Eq. (18), p. 12 (PDF 12)

import Mathlib
import Definitions.hex_d7.hex_ea.Def_IndistCorr_Basic
import Definitions.hex_b8.hex_26.Def_IndistCorr_SlaterTensors

namespace IndistCorr

open Matrix
open scoped ComplexOrder Kronecker

/-- **Eq. (18)** (arXiv:quant-ph/0203060v1, p. 12). For every antisymmetric complex
`(2K) × (2K)` matrix `w`,
`det w = ((1/(2^K K!)) Σ_{i₁…i_{2K}} ε_{i₁…i_{2K}} w_{i₁i₂} ⋯ w_{i_{2K−1}i_{2K}})²`. -/
theorem eq_18_pfaffian (K : ℕ) (w : Matrix (Fin (2 * K)) (Fin (2 * K)) ℂ) (hw : wᵀ = -w) :
    w.det = ((1 / ((2 : ℂ) ^ K * (K.factorial : ℂ))) *
      ∑ i : Fin (2 * K) → Fin (2 * K), (levi i : ℂ) * pairProd (N := K) w i) ^ 2 := by sorry

end IndistCorr
