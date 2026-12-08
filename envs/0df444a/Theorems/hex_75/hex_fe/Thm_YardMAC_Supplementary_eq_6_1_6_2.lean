-- Prove2me | Theorems.hex_75.hex_fe.Thm_YardMAC_Supplementary_eq_6_1_6_2
-- name    : YardMAC.Supplementary.eq_6_1_6_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:26:00.078404+00:00
-- url     : https://prove2.me/theorems/75fe3db6-ede6-5d9a-a6cb-8098279f5b4a
-- title:
--   Eq. (6.1)–(6.2) — Fuchs–van de Graaf bounds $1-\sqrt F\le T/2\le\sqrt{1-F}$ and $1-T\le F\le1-T^2/4$
-- statement:
--   Let $\rho,\sigma$ be density matrices on the same finite-dimensional complex Hilbert space. Write
--   $$F=F(\rho,\sigma)=\Bigl(\operatorname{Tr}\sqrt{\sqrt\rho\,\sigma\sqrt\rho}\Bigr)^2$$
--   for the (squared) fidelity and $T=|\rho-\sigma|_1=\operatorname{Tr}\sqrt{(\rho-\sigma)^\dagger(\rho-\sigma)}$ for the (unhalved) trace distance. Then all four inequalities hold:
--   $$1-\sqrt F\;\le\;T/2\;\le\;\sqrt{1-F},\qquad(6.1)$$
--   $$1-T\;\le\;F\;\le\;1-T^2/4.\qquad(6.2)$$
--
--   These relate the two distance measures used throughout the coding theorems.
--
--   Differences from the source:
--   - encoding: density matrices on "the same (or isomorphic) Hilbert spaces" → two density matrices indexed by one finite type A; reason: an isomorphism of Hilbert spaces is a relabelling of a basis, which changes neither F nor T
-- source:
--   arXiv:quant-ph/0506050v1, Eq. (6.1)–(6.2), p. 73

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_53.hex_4a.Def_QAlgorithms_Papers_Independent_Information100_P67

noncomputable section

namespace YardMAC.Supplementary

open QAlgorithms
open QAlgorithms.Papers.Independent.Information100.P67 (squaredFidelity)

/-- Eq. (6.1)–(6.2), p. 73 (PDF 82). For density matrices `ρ, σ` on the same finite-dimensional
space, with `F = F(ρ, σ) = (Tr √(√ρ σ √ρ))²` the SQUARED fidelity (p. 12, PDF 21) and
`T = |ρ − σ|₁` the full (unhalved) trace norm (p. 11, PDF 20):
`1 − √F ≤ T/2 ≤ √(1 − F)` (6.1) and `1 − T ≤ F ≤ 1 − T²/4` (6.2). -/
theorem eq_6_1_6_2 {A : Type*} [Fintype A] [DecidableEq A]
    (ρ σ : Matrix A A ℂ) (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    (1 - Real.sqrt (squaredFidelity ρ σ) ≤ traceNorm (ρ - σ) / 2 ∧
      traceNorm (ρ - σ) / 2 ≤ Real.sqrt (1 - squaredFidelity ρ σ)) ∧
    (1 - traceNorm (ρ - σ) ≤ squaredFidelity ρ σ ∧
      squaredFidelity ρ σ ≤ 1 - traceNorm (ρ - σ) ^ 2 / 4) := by sorry

end YardMAC.Supplementary
