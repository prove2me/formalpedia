-- Prove2me | Theorems.hex_aa.hex_3e.Thm_GaussFlowTest_theorem_D_10
-- name    : GaussFlowTest.theorem_D_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:46:10.134576+00:00
-- url     : https://prove2.me/theorems/aa3e2e37-fd6f-5ddc-a4e2-d04d7dec955b
-- title:
--   Theorem D.10 — global bounds for the $q$-copy tests: $R_{T,q}\le U_q(d_T^2)$ and the lower bounds (D.115)-(D.118)
-- statement:
--   For every $n$ and $q\ge2$: the projectors of Definition D.8 are perfectly complete; every unit input satisfies $R_{T,q}(\psi)\le1-(1-d_T(\psi)^2)^q$ (D.114) (for $G_F^\sigma$, inputs of parity $\sigma$; for $G$, $q\ge3$); with $\ell_{GF}=\ell_{G_0}=\ell_{1/8}$, $\ell_S=\ell_{1/6}$, $\ell_C=\ell_{1/4}$: $R_{T,q}\ge1-(1-\ell_T(d_T^2))^{\lfloor q/2\rfloor}$ for $T\in\{G_F,S,G_0,C\}$ (D.115); $R_{G,3}\ge\frac49\ell_B(d_G^2)$ (D.116); $R_{G,q}\ge1-(1-\ell_B(d_G^2))^{\lfloor q/4\rfloor}$ for $q\ge4$ (D.117); and for $q\ge4$ every family satisfies $R_{T,q}\ge1-(1-3d_T^2/32)^{\lfloor q/4\rfloor}$ (D.118).
--
--   Differences from the source:
--   - encoding: Hilbert space $H$ and $H^{\otimes q}$ → $\ell^2(\iota)$ and $\ell^2(\mathrm{Fin}\,q\to\iota)$, copies 0-based, projectors given by their closed ranges; reason: every Hilbert space has an orthonormal basis; same instances
--   - encoding: Haar averages of copy rotations $\Gamma(I_n\otimes O)$ → the projectors onto the vectors unchanged by the rotations, written through Bargmann functions ($F(z)\mapsto F(zO)$); reason: the Haar average of a unitary representation is the projector onto its fixed vectors ((C.10), (F.11)-(F.12)); Bargmann functions determine vectors
-- source:
--   arXiv:2609.40270v1, Theorem D.10, p. 37

import Definitions.hex_1d.hex_1d.Def_GaussFlowTest_Boson
import Definitions.hex_6f.hex_64.Def_GaussFlowTest_Fermion

namespace GaussFlowTest

open GaussTesting FermiCap.Gaussian Asymptotics
/-- **Theorem D.10** (upper and lower bounds for higher-copy tests), arXiv:2609.40270v1, p. 37.
The projectors of Definition D.8 are perfectly complete; for every unit input
`R_{T,q}(ψ) ≤ 1 − (1 − d_T²)^q` (D.114) (for `G_F^σ`, inputs of parity `σ`); with
`ℓ_{GF} = ℓ_{G0} = ℓ_{1/8}`, `ℓ_S = ℓ_{1/6}`, `ℓ_C = ℓ_{1/4}`:
`R_{T,q} ≥ 1 − (1 − ℓ_T(d_T²))^{⌊q/2⌋}` for `T ∈ {G_F, S, G0, C}`, `q ≥ 2` (D.115);
`R_{G,3} ≥ (4/9) ℓ_B(d_G²)` (D.116); `R_{G,q} ≥ 1 − (1 − ℓ_B(d_G²))^{⌊q/4⌋}`, `q ≥ 4` (D.117); and for
`q ≥ 4` every family has `R_{T,q} ≥ 1 − (1 − 3d_T²/32)^{⌊q/4⌋}` (D.118). -/
theorem theorem_D_10 (n q : ℕ) (hq : 2 ≤ q) :
    (PerfectlyComplete (testGFq n q) (Gf n) ∧ PerfectlyComplete (testSq n q) (slaterSet n) ∧
      PerfectlyComplete (testG0q n q) (Gb0 n) ∧ PerfectlyComplete (testCq n q) (Coh n) ∧
      (3 ≤ q → PerfectlyComplete (testGq n q) (Gb n))) ∧
    (∀ ψ : Ell2 (Qubits n), ‖ψ‖ = 1 →
      rejProb (testGFq n q) ψ ≤ Uq q (distTo ψ (Gf n) ^ 2) ∧
      (∀ σ : Fin 2, ψ ∈ paritySector n σ → rejProb (testGFq n q) ψ ≤ Uq q (distTo ψ (GFsig n σ) ^ 2)) ∧
      rejProb (testSq n q) ψ ≤ Uq q (distTo ψ (slaterSet n) ^ 2) ∧
      1 - (1 - ellK (1 / 8) (distTo ψ (Gf n) ^ 2)) ^ (q / 2) ≤ rejProb (testGFq n q) ψ ∧
      1 - (1 - ellK (1 / 6) (distTo ψ (slaterSet n) ^ 2)) ^ (q / 2) ≤ rejProb (testSq n q) ψ ∧
      (4 ≤ q → 1 - (1 - 3 * distTo ψ (Gf n) ^ 2 / 32) ^ (q / 4) ≤ rejProb (testGFq n q) ψ ∧
        1 - (1 - 3 * distTo ψ (slaterSet n) ^ 2 / 32) ^ (q / 4) ≤ rejProb (testSq n q) ψ)) ∧
    (∀ ψ : Ell2 (Fin n → ℕ), ‖ψ‖ = 1 →
      rejProb (testG0q n q) ψ ≤ Uq q (distTo ψ (Gb0 n) ^ 2) ∧
      rejProb (testCq n q) ψ ≤ Uq q (distTo ψ (Coh n) ^ 2) ∧
      (3 ≤ q → rejProb (testGq n q) ψ ≤ Uq q (distTo ψ (Gb n) ^ 2)) ∧
      1 - (1 - ellK (1 / 8) (distTo ψ (Gb0 n) ^ 2)) ^ (q / 2) ≤ rejProb (testG0q n q) ψ ∧
      1 - (1 - ellK (1 / 4) (distTo ψ (Coh n) ^ 2)) ^ (q / 2) ≤ rejProb (testCq n q) ψ ∧
      4 / 9 * ellB (distTo ψ (Gb n) ^ 2) ≤ rejProb (testGq n 3) ψ ∧
      (4 ≤ q → 1 - (1 - ellB (distTo ψ (Gb n) ^ 2)) ^ (q / 4) ≤ rejProb (testGq n q) ψ) ∧
      (4 ≤ q → 1 - (1 - 3 * distTo ψ (Gb0 n) ^ 2 / 32) ^ (q / 4) ≤ rejProb (testG0q n q) ψ ∧
        1 - (1 - 3 * distTo ψ (Coh n) ^ 2 / 32) ^ (q / 4) ≤ rejProb (testCq n q) ψ ∧
        1 - (1 - 3 * distTo ψ (Gb n) ^ 2 / 32) ^ (q / 4) ≤ rejProb (testGq n q) ψ)) := by sorry

end GaussFlowTest
