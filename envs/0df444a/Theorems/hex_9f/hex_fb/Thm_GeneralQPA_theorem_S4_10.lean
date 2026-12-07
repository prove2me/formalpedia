-- Prove2me | Theorems.hex_9f.hex_fb.Thm_GeneralQPA_theorem_S4_10
-- name    : GeneralQPA.theorem_S4_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:03.730596+00:00
-- url     : https://prove2.me/theorems/9ffb2e57-62fe-5b7d-bd82-a4d7ae4b384c
-- title:
--   Theorem S4.10 — single-output all-site asymptotics of overhang removal
-- statement:
--   Let $p$ be a nondegenerate sorted spectrum ($p_1>\dots>p_d\ge0$) and $1\le k\le d$. For $m=1$ output, the worst-case all-site utility of the overhang-removal protocol satisfies
--
--   $$ {}^k\mathcal F_{\mathrm{all}}=1-\frac1n\sum_{i\ne k}\frac{p_i}{D_{k,i}^2}+o_{d,r}(n^{-1}),\qquad D_{k,i}=p_k-p_i.$$
--
--   This is the case $m=1$ of the intensive formula, Eq. (11), and recovers the principal-eigenstate result for $k=1$.
--
--   Differences from the source:
--   - reading: kF_all of the overhang-removal protocol → the worst-case utility inf_{U∈SU(d)} F((U|k⟩⟨k|U†)^{⊗m}, T((U diag(p) U†)^{⊗n})); reason: Eq. (S13a); U|k⟩⟨k|U† is ψ_k for nondegenerate p_k
--   - encoding: o_{d,r}(n^{−1}) → ∀ η > 0 ∃ N ∀ n ≥ N: |error| ≤ η/n; reason: Section S1 A
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Theorem S4.10, p. 24 (PDF 40)

import Mathlib
import Definitions.hex_30.hex_13.Def_GeneralQPA_Channels
import Definitions.hex_3b.hex_f3.Def_GeneralQPA_Rates

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Theorem S4.10 (Single-output asymptotics), PDF 40. For a nondegenerate sorted spectrum and
`m = 1`, the all-site utility of the overhang-removal protocol is
`kF_all = 1 − (1/n) Σ_{i≠k} p_i/D_{k,i}² + o_{d,r}(n^{−1})` (Eq. (S132)). -/
theorem theorem_S4_10 {d : ℕ} (p : Fin d → ℝ) (hp : IsNondegSpectrum p) (k : Fin d) :
    ∀ η > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N,
      |worstAllSite k n 1 p (overhangProtocol d k n 1) -
          (1 - (1 / (n : ℝ)) * ∑ i ∈ Finset.univ.erase k, p i / specGap p k i ^ 2)| ≤
        η / n := by sorry

end GeneralQPA
