-- Prove2me | Theorems.hex_b3.hex_1f.Thm_OneShotDecoupling_lemma_A_2
-- name    : OneShotDecoupling.lemma_A_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:09.513741+00:00
-- url     : https://prove2.me/theorems/b31f3c44-da31-5c5a-b895-1f72d3371a0f
-- title:
--   Lemma A.2 — superadditivity $H^{\varepsilon+\varepsilon'}_{\min}(AA'|BB')_{\rho\otimes\rho'}\ge H^\varepsilon_{\min}+H^{\varepsilon'}_{\min}$
-- statement:
--   Let $\varepsilon,\varepsilon'\ge0$, $\rho_{AB}\in\mathcal S_=(\mathcal H_{AB})$ and $\rho'_{A'B'}\in\mathcal S_=(\mathcal H_{A'B'})$. Then $H^{\varepsilon+\varepsilon'}_{\min}(AA'|BB')_{\rho\otimes\rho'}\ge H^\varepsilon_{\min}(A|B)_\rho+H^{\varepsilon'}_{\min}(A'|B')_{\rho'}$.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H_A (Sec. 2.1 standing assumption) → C^A for a finite type A; operators Matrix A A C, bipartite operators on A × B (Kronecker order); reason: every finite-dimensional Hilbert space is isometric to C^d and all quantities are basis independent; same instances
--   - encoding: entropies with values in R ∪ {±∞} (log 0 = −∞, sup over an empty set) → EReal-valued entropies (published LeftoverQKD.minEntropy / smoothHmin, local Hmax, H2, smoothHmax); reason: Lean convention for the extended reals; no junk value of R-valued sSup, sInf or log enters; same instances
--   - encoding: ρ_AB ⊗ ρ'_{A'B'} as an operator for the split AA' | BB' → the operator on (A × A') × (B × B') with entries ρ(a,b)(a2,b2)·ρ'(a',b')(a2',b2'); reason: the canonical regrouping H_AB ⊗ H_{A'B'} ≅ H_{AA'} ⊗ H_{BB'}; same operator
-- source:
--   Dupuis, Berta, Wullschleger, Renner, One-Shot Decoupling, arXiv:1012.6044v3, Lemma A.2, p. 31

import Mathlib
import Definitions.hex_c2.hex_0b.Def_OneShotDecoupling_Entropies

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

namespace OneShotDecoupling

/-- **Lemma A.2**, p. 31, (124). Let `ε, ε' ≥ 0`, `ρ_AB ∈ S_=(H_AB)`, `ρ'_{A'B'} ∈ S_=(H_{A'B'})`.
Then `H^{ε+ε'}_min(AA'|BB')_{ρ⊗ρ'} ≥ H^ε_min(A|B)_ρ + H^{ε'}_min(A'|B')_{ρ'}`; `ρ ⊗ ρ'` is written on
`(H_A ⊗ H_{A'}) ⊗ (H_B ⊗ H_{B'})`. -/
theorem lemma_A_2 {A B A' B' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (ε ε' : ℝ) (hε : 0 ≤ ε) (hε' : 0 ≤ ε')
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : LeftoverQKD.IsState ρ)
    (ρ' : Matrix (A' × B') (A' × B') ℂ) (hρ' : LeftoverQKD.IsState ρ') :
    LeftoverQKD.smoothHmin ε ρ + LeftoverQKD.smoothHmin ε' ρ' ≤
      LeftoverQKD.smoothHmin (ε + ε')
        (Matrix.of fun (p q : (A × A') × (B × B')) =>
          ρ (p.1.1, p.2.1) (q.1.1, q.2.1) * ρ' (p.1.2, p.2.2) (q.1.2, q.2.2)) := by sorry

end OneShotDecoupling
