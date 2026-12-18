-- Prove2me | Theorems.hex_59.hex_05.Thm_NLTMGauged_proposition_17
-- name    : NLTMGauged.proposition_17
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:14.439641+00:00
-- url     : https://prove2.me/theorems/5905ab37-abd8-5fd8-891c-cfb334f9880c
-- title:
--   Proposition 17 — small-set expansion and min{m_X, m_Z} ≥ c_m n give B_n ≥ β(min{m_X,m_Z}/n)⌊αn/2⌋ ≥ (αβc_m/4)n for n ≥ 4/α
-- statement:
--   Let $H_X,H_Z$ define a ternary CSS code (Eq. (140)) with $k\ge1$, $(\alpha,\beta)$-small-set expansion (Definition 16), and $\min\{m_X,m_Z\}\ge c_mn$ with $c_m>0$. If $n\ge4/\alpha$, the energy barrier of the check list (rows of $H_X$ as $X$-checks, rows of $H_Z$ as $Z$-checks) satisfies $B_n\ge\beta\frac{\min\{m_X,m_Z\}}{n}\lfloor\alpha n/2\rfloor\ge\frac{\alpha\beta c_m}{4}n$.
--
--   Differences from the source:
--   - generalization: 'Suppose the family has (α,β)-small-set expansion and min{m_X,m_Z} ≥ c_m n with constants independent of n; then for every sufficiently large code in the family' → every single code with these properties and n ≥ 4/α (the explicit threshold of the proof); reason: a per-code statement with an explicit threshold implies the family statement
--   - encoding: energy barrier B_n ∈ ℕ (defined when a nontrivial logical exists) → energyBarrier S ∈ ℕ∞ (⊤ when none exists); reason: k ≥ 1 is assumed, so nontrivial logicals exist and the value is the paper's
-- source:
--   Wei, Han, Li, Liu, NLTM Hamiltonians from gauged sheaf quantum locally testable codes, arXiv:2609.40220v1, Proposition 17, p. 28

import Mathlib
import Definitions.hex_dd.hex_7d.Def_NLTMGauged_SmallSetExpansion

open Matrix

namespace NLTMGauged

/-- **Proposition 17** (linear energy barrier from small-set expansion, arXiv:2609.40220v1, p. 28),
in per-code form with the explicit size threshold of its proof. Let `H_X, H_Z` define a ternary CSS
code (Eq. (140)) with `k ≥ 1`, `(α, β)`-small-set expansion and `min{m_X, m_Z} ≥ c_m n` with
`c_m > 0`. If `n ≥ 4/α`, the energy barrier of the check list (rows of `H_X` as `X`-checks, rows
of `H_Z` as `Z`-checks) satisfies
`B_n ≥ β (min{m_X, m_Z}/n) ⌊αn/2⌋ ≥ (αβc_m/4) n`. -/
theorem proposition_17 (n mX mZ k : ℕ) (HX : Matrix (Fin mX) (Fin n) (ZMod 3))
    (HZ : Matrix (Fin mZ) (Fin n) (ZMod 3)) (hcss : IsTernaryCSS HX HZ k) (hk : 1 ≤ k)
    (α β cm : ℝ) (hsse : SmallSetExpansion HX HZ α β) (hcm : 0 < cm)
    (hm : cm * n ≤ (min mX mZ : ℕ)) (hn : 4 / α ≤ n) :
    ENNReal.ofReal (β * ((min mX mZ : ℕ) : ℝ) / n * ⌊α * n / 2⌋₊) ≤
        ((energyBarrier (cssChecks HX HZ) : ℕ∞) : ENNReal) ∧
      α * β * cm / 4 * n ≤ β * ((min mX mZ : ℕ) : ℝ) / n * ⌊α * n / 2⌋₊ := by sorry

end NLTMGauged
