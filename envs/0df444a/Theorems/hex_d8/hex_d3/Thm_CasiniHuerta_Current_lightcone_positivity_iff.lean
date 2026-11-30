-- Prove2me | Theorems.hex_d8.hex_d3.Thm_CasiniHuerta_Current_lightcone_positivity_iff
-- name    : CasiniHuerta.Current.lightcone_positivity_iff
-- status  : Proved
-- author  : @naimengye
-- created : 2026-11-25T18:32:29.734493+00:00
-- url     : https://prove2.me/theorems/d8d35384-7b86-5744-97ea-a0b395f07838
-- title:
--   Eqs. (17)–(18) — light-cone positivity of the bi-current is equivalent to $2F\ge G\ge0$
-- statement:
--   Let $D\ge2$, let $F, G$ be any real functions, let $s$ be a space-like vector with $l = \sqrt{s\cdot s}$, and let $J^{\mu\nu}(s)$ be the bi-current (15). Then
--   $$\eta_{1\mu}\,J^{\mu\nu}(s)\,\eta_{2\nu}\ \ge\ 0\quad\text{for all }\eta_1,\eta_2\text{ in the closed future light cone} \qquad (17)$$
--   holds if and only if
--   $$2F(l)\ \ge\ G(l)\ \ge\ 0. \qquad (18)$$
--
--   Positivity (17) expresses the positivity and monotonicity of the mutual information of an extensive theory; (18) is the second constraint behind the C-theorem (20).
--
--   Differences from the source:
--   - reading: η₁, η₂ in the positive light cone → η₁, η₂ in the closed future light cone {η⁰ ≥ 0, η·η ≤ 0}; reason: the normals of the paper's Cauchy surfaces range over future time-like vectors, whose closure is this cone; the closed and the open cone give the same condition by continuity
-- source:
--   Casini & Huerta, Remarks on the entanglement entropy for disconnected regions, arXiv:0812.1773v2 (JHEP 2009; preprint basis), p. 5 (PDF 5), Eqs. (17)–(18)

import Mathlib
import Definitions.hex_16.hex_bc.Def_CasiniHuerta_Current_biCurrent

namespace CasiniHuerta.Current

/-- arXiv:0812.1773v2, Eqs. (17)–(18), p. 5 (PDF 5). For `D ≥ 2`, any functions `F, G` and any
space-like `s` with `l = √(s·s)`, the bi-current (15) satisfies
`η₁_μ J^{μν}(s) η₂_ν ≥ 0` for all `η₁, η₂` in the closed future light cone (17) if and only if
`2F(l) ≥ G(l) ≥ 0` (18). -/
theorem lightcone_positivity_iff (D : ℕ) [NeZero D] (hD : 2 ≤ D) (F G : ℝ → ℝ)
    (s : Fin D → ℝ) (hs : IsSpacelike s) :
    IsLightConePositiveAt D F G s ↔
      (G (lorentzLength s) ≤ 2 * F (lorentzLength s) ∧ 0 ≤ G (lorentzLength s)) := by sorry

end CasiniHuerta.Current
