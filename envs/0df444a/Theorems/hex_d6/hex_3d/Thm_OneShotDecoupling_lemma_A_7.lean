-- Prove2me | Theorems.hex_d6.hex_3d.Thm_OneShotDecoupling_lemma_A_7
-- name    : OneShotDecoupling.lemma_A_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:23.325563+00:00
-- url     : https://prove2.me/theorems/d63d6e07-0072-50ce-8ac5-7c7d19494474
-- title:
--   Lemma A.7 — $H^\varepsilon_{\min}(A|BX)_\rho=H^\varepsilon_{\min}(AX'|BX)_\rho$ for a copied classical register
-- statement:
--   Let $\varepsilon\ge0$ and $\rho_{ABXX'}=\sum_xp_x\rho^x_{AB}\otimes|x\rangle\langle x|_X\otimes|x\rangle\langle x|_{X'}\in\mathcal S_=(\mathcal H_{ABXX'})$ with $\rho^x_{AB}\in\mathcal S_=(\mathcal H_{AB})$. Then $H^\varepsilon_{\min}(A|BX)_\rho=H^\varepsilon_{\min}(AX'|BX)_\rho$; the left side is evaluated on $\rho_{ABX}=\operatorname{Tr}_{X'}\rho_{ABXX'}$.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H_A (Sec. 2.1 standing assumption) → C^A for a finite type A; operators Matrix A A C, bipartite operators on A × B (Kronecker order); reason: every finite-dimensional Hilbert space is isometric to C^d and all quantities are basis independent; same instances
--   - encoding: entropies with values in R ∪ {±∞} (log 0 = −∞, sup over an empty set) → EReal-valued entropies (published LeftoverQKD.minEntropy / smoothHmin, local Hmax, H2, smoothHmax); reason: Lean convention for the extended reals; no junk value of R-valued sSup, sInf or log enters; same instances
--   - encoding: ρ_ABX = Σ_x p_x ρ^x_AB ⊗ |x⟩⟨x|_X ∈ S_=(H_ABX) with ρ^x_AB ∈ S_= → p_x ≥ 0 and Σ_x p_x = 1, ρ^x states, |x⟩ the standard basis of C^X (cqState on A × (B × X)); reason: positivity and unit trace of ρ_ABX with normalized ρ^x are equivalent to p being a probability vector; any orthonormal basis is mapped to the standard one by a unitary on X, which leaves every entropy unchanged
-- source:
--   Dupuis, Berta, Wullschleger, Renner, One-Shot Decoupling, arXiv:1012.6044v3, Lemma A.7, p. 33

import Mathlib
import Definitions.hex_c2.hex_0b.Def_OneShotDecoupling_Entropies

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

namespace OneShotDecoupling

/-- **Lemma A.7**, p. 33, (136). Let `ε ≥ 0` and
`ρ_ABXX' = Σ_x p_x ρ^x_AB ⊗ |x⟩⟨x|_X ⊗ |x⟩⟨x|_{X'} ∈ S_=(H_ABXX')` with `ρ^x_AB ∈ S_=(H_AB)`. Then
`H^ε_min(A|BX)_ρ = H^ε_min(AX'|BX)_ρ`; the left side is evaluated on `ρ_ABX = Tr_{X'} ρ_ABXX'`. -/
theorem lemma_A_7 {A B X : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype X]
    [DecidableEq X]
    (ε : ℝ) (hε : 0 ≤ ε) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (ρx : X → Matrix (A × B) (A × B) ℂ) (hρx : ∀ x, LeftoverQKD.IsState (ρx x)) :
    LeftoverQKD.smoothHmin ε
        (Matrix.of fun (r s : A × (B × X)) =>
          ∑ x' : X, cqStateCopy p ρx ((r.1, x'), r.2) ((s.1, x'), s.2)) =
      LeftoverQKD.smoothHmin ε (cqStateCopy p ρx) := by sorry

end OneShotDecoupling
