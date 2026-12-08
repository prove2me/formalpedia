-- Prove2me | Theorems.hex_ba.hex_f7.Thm_OneShotDecoupling_lemma_A_8
-- name    : OneShotDecoupling.lemma_A_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:24.719837+00:00
-- url     : https://prove2.me/theorems/baf7d5a1-2447-56b4-bd9f-b63beb1d0499
-- title:
--   Lemma A.8 — chain rule $H^{\varepsilon+2\varepsilon'+\varepsilon''}_{\min}(AB|C)\ge H^{\varepsilon'}_{\min}(A|BC)+H^{\varepsilon''}_{\min}(B|C)-\log\frac2{\varepsilon^2}$
-- statement:
--   Let $\varepsilon>0$, $\varepsilon',\varepsilon''\ge0$ and $\rho_{ABC}\in\mathcal S_=(\mathcal H_{ABC})$. Then $H^{\varepsilon+2\varepsilon'+\varepsilon''}_{\min}(AB|C)_\rho\ge H^{\varepsilon'}_{\min}(A|BC)_\rho+H^{\varepsilon''}_{\min}(B|C)_\rho-\log\frac2{\varepsilon^2}$.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H_A (Sec. 2.1 standing assumption) → C^A for a finite type A; operators Matrix A A C, bipartite operators on A × B (Kronecker order); reason: every finite-dimensional Hilbert space is isometric to C^d and all quantities are basis independent; same instances
--   - encoding: entropies with values in R ∪ {±∞} (log 0 = −∞, sup over an empty set) → EReal-valued entropies (published LeftoverQKD.minEntropy / smoothHmin, local Hmax, H2, smoothHmax); reason: Lean convention for the extended reals; no junk value of R-valued sSup, sInf or log enters; same instances
--   - encoding: ρ_ABC for the splits AB|C, A|BC and its marginal ρ_BC → ρ on (A × B) × C, its regrouping along Equiv.prodAssoc for A|BC, and Tr_A ρ; reason: canonical identifications of H_A ⊗ H_B ⊗ H_C; same operators
-- source:
--   Dupuis, Berta, Wullschleger, Renner, One-Shot Decoupling, arXiv:1012.6044v3, Lemma A.8, p. 33

import Mathlib
import Definitions.hex_c2.hex_0b.Def_OneShotDecoupling_Entropies

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

namespace OneShotDecoupling

/-- **Lemma A.8**, p. 33, (140). Let `ε > 0`, `ε', ε'' ≥ 0` and `ρ_ABC ∈ S_=(H_ABC)`. Then
`H^{ε+2ε'+ε''}_min(AB|C)_ρ ≥ H^{ε'}_min(A|BC)_ρ + H^{ε''}_min(B|C)_ρ − log(2/ε²)`, with `ρ_BC = Tr_A ρ`
and `ρ` regrouped on `H_A ⊗ (H_B ⊗ H_C)` for `A|BC`. -/
theorem lemma_A_8 {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C]
    [DecidableEq C]
    (ε ε' ε'' : ℝ) (hε : 0 < ε) (hε' : 0 ≤ ε') (hε'' : 0 ≤ ε'')
    (ρ : Matrix ((A × B) × C) ((A × B) × C) ℂ) (hρ : LeftoverQKD.IsState ρ) :
    LeftoverQKD.smoothHmin ε' (ρ.submatrix (Equiv.prodAssoc A B C).symm (Equiv.prodAssoc A B C).symm) +
        LeftoverQKD.smoothHmin ε''
          (Matrix.of fun (p q : B × C) => ∑ a : A, ρ ((a, p.1), p.2) ((a, q.1), q.2)) -
        ((Real.logb 2 (2 / ε ^ 2) : ℝ) : EReal)
      ≤ LeftoverQKD.smoothHmin (ε + 2 * ε' + ε'') ρ := by sorry

end OneShotDecoupling
