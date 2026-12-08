-- Prove2me | Theorems.hex_93.hex_63.Thm_OneShotDecoupling_lemma_A_1
-- name    : OneShotDecoupling.lemma_A_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:00.621813+00:00
-- url     : https://prove2.me/theorems/9363d740-7b00-580d-b1c5-abae8f1b0b8c
-- title:
--   Lemma A.1 — $H_2(A|B)_\rho\ge H_{\min}(A|B)_\rho$
-- statement:
--   For $\rho_{AB}\in\mathcal S_\le(\mathcal H_{AB})$, $H_2(A|B)_\rho\ge H_{\min}(A|B)_\rho$.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H_A (Sec. 2.1 standing assumption) → C^A for a finite type A; operators Matrix A A C, bipartite operators on A × B (Kronecker order); reason: every finite-dimensional Hilbert space is isometric to C^d and all quantities are basis independent; same instances
--   - encoding: entropies with values in R ∪ {±∞} (log 0 = −∞, sup over an empty set) → EReal-valued entropies (published LeftoverQKD.minEntropy / smoothHmin, local Hmax, H2, smoothHmax); reason: Lean convention for the extended reals; no junk value of R-valued sSup, sInf or log enters; same instances
--   - reading: H_2 (Definition 2.9) uses σ_B^{−1/4} for σ_B ∈ S_=(H_B) and is defined for ρ ∈ S_≤ → supremum over normalized σ_B with supp ρ_B ⊆ supp σ_B, σ_B^{−1/4} the inverse power on the support; the formula is applied to every PSD operator (τ = J(T) of an arbitrary CPM may have trace > 1); reason: σ_B^{−1/4} is undefined off the support; with a generalized inverse and σ_B ⊥ ρ_B the trace would be 0 and H_2 = +∞, which would make (30) claim 0 ≥ a positive average; Theorem 3.3 itself applies H_2 to τ of any CPM
-- source:
--   Dupuis, Berta, Wullschleger, Renner, One-Shot Decoupling, arXiv:1012.6044v3, Lemma A.1, p. 31

import Mathlib
import Definitions.hex_c2.hex_0b.Def_OneShotDecoupling_Entropies

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

namespace OneShotDecoupling

/-- **Lemma A.1**, p. 31. For `ρ_AB ∈ S_≤(H_AB)`, `H_2(A|B)_ρ ≥ H_min(A|B)_ρ`. -/
theorem lemma_A_1 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : LeftoverQKD.IsSubnorm ρ) :
    LeftoverQKD.minEntropy ρ ≤ H2 ρ := by sorry

end OneShotDecoupling
