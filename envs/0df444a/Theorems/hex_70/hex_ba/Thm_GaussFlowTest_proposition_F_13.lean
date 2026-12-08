-- Prove2me | Theorems.hex_70.hex_ba.Thm_GaussFlowTest_proposition_F_13
-- name    : GaussFlowTest.proposition_F_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:45:50.905592+00:00
-- url     : https://prove2.me/theorems/70baa139-87d2-57ee-b17f-fad2acf19cc6
-- title:
--   Proposition F.13 — a perfectly complete two-copy test for $G$ is the identity on $\mathrm{Sym}^2(F_n)$
-- statement:
--   For every $n$ and every operator $0\le E\le I$ on $F_n^{\otimes2}$ with $\langle g^{\otimes2},Eg^{\otimes2}\rangle=1$ for all $g\in G$ (F.84): $Ex=x$ for every $x\in\mathrm{Sym}^2(F_n)$, and $\langle\psi^{\otimes2},E\psi^{\otimes2}\rangle=1$ for every unit $\psi$.
--
--   Differences from the source:
--   - encoding: Fock space $F_n$ and the families $G,G_0,C$ → $\ell^2(\mathrm{Fin}\,n\to\mathbb N)$ and the published `GaussTesting.Gb`, `Gb0`, `Coh` (all phases, no energy bound); reason: same objects
-- source:
--   arXiv:2609.40270v1, Proposition F.13, p. 78

import Definitions.hex_1d.hex_1d.Def_GaussFlowTest_Boson

namespace GaussFlowTest

open GaussTesting Asymptotics
/-- **Proposition F.13** (impossibility of a two-copy full-Gaussian test), arXiv:2609.40270v1, p. 78.
If an acceptance operator `0 ≤ E ≤ I` on `F_n^{⊗2}` satisfies `⟨g^{⊗2}, E g^{⊗2}⟩ = 1` for every
`g ∈ G` (F.84), then `E` acts as the identity on `Sym²(F_n)`; it therefore accepts every pure tensor
square. -/
theorem proposition_F_13 (n : ℕ) (E : Ell2 (Fin 2 → Fin n → ℕ) →L[ℂ] Ell2 (Fin 2 → Fin n → ℕ))
    (hE0 : E.IsPositive) (hE1 : (1 - E).IsPositive)
    (hG : ∀ g ∈ Gb n, (inner ℂ (tpow 2 g) (E (tpow 2 g))).re = 1) :
    (∀ x ∈ symSub (Fin n → ℕ) 2, E x = x) ∧
      ∀ ψ : Ell2 (Fin n → ℕ), ‖ψ‖ = 1 → (inner ℂ (tpow 2 ψ) (E (tpow 2 ψ))).re = 1 := by sorry

end GaussFlowTest
