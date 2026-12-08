-- Prove2me | Theorems.hex_7a.hex_52.Thm_GaussFlowTest_lemma_F_4
-- name    : GaussFlowTest.lemma_F_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:36:08.682895+00:00
-- url     : https://prove2.me/theorems/7a526209-6c98-5b50-8f03-85c5eca2597a
-- title:
--   Lemma F.4 — $R_{G_0,2}(\psi)=0$ iff $\psi\in G_0$
-- statement:
--   For every $n$ and every unit $\psi\in F_n$ (no moment assumption), $R_{G_0,2}(\psi)=0$ iff $\psi\in G_0$, where $P_{G_0,2}$ averages the rotations of the two copies (F.15).
--
--   Differences from the source:
--   - encoding: Fock space $F_n$ and the families $G,G_0,C$ → $\ell^2(\mathrm{Fin}\,n\to\mathbb N)$ and the published `GaussTesting.Gb`, `Gb0`, `Coh` (all phases, no energy bound); reason: same objects
--   - encoding: Haar averages of copy rotations $\Gamma(I_n\otimes O)$ → the projectors onto the vectors unchanged by the rotations, written through Bargmann functions ($F(z)\mapsto F(zO)$); reason: the Haar average of a unitary representation is the projector onto its fixed vectors ((C.10), (F.11)-(F.12)); Bargmann functions determine vectors
-- source:
--   arXiv:2609.40270v1, Lemma F.4, p. 69

import Definitions.hex_1d.hex_1d.Def_GaussFlowTest_Boson

namespace GaussFlowTest

open GaussTesting Asymptotics
/-- **Lemma F.4** (exact centered-Gaussian criterion), arXiv:2609.40270v1, p. 69.
For a unit `ψ ∈ F_n`, `R_{G0,2}(ψ) = 0` iff `ψ ∈ G0` (no moment assumption). -/
theorem lemma_F_4 (n : ℕ) (ψ : Ell2 (Fin n → ℕ)) (hψ : ‖ψ‖ = 1) :
    rejProb (testG0q n 2) ψ = 0 ↔ ψ ∈ Gb0 n := by sorry

end GaussFlowTest
