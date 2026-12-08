-- Prove2me | Theorems.hex_64.hex_1e.Thm_GaussFlowTest_eq_D_101
-- name    : GaussFlowTest.eq_D_101
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:38:51.724892+00:00
-- url     : https://prove2.me/theorems/641e690b-3b7c-5260-8e00-25221debdf65
-- title:
--   Eq. (D.101) with Table V — perfect completeness and $\|(I-P_{T,q})D(g^{\otimes q})[\eta]\|^2\ge\lambda_{T,q}$
-- statement:
--   For every $n$ and $q\ge2$: the projectors of Definition D.8 are perfectly complete ($R_{T,q}(g)=0$ for $g\in T$; for $G$, $q\ge3$). For every closest target $g$ and unit deviation $\eta$ as in (D.10) ($\psi=\sqrt{1-d^2}g+d\eta$, $d=d_T(\psi)\in(0,1)$, $\langle g,\eta\rangle=0$; for $G_F^\sigma$ an input of parity $\sigma$), $\|(I-P_{T,q})D(g^{\otimes q})[\eta]\|^2\ge\lambda_{T,q}$ with $\lambda=q(q-1)/(q+2)$ for $G_F^\sigma$, $G_F$, $G_0$; $q(q-1)/(q+1)$ for $S$; $q-1$ for $C$; $(q-1)(q-2)/q$ for $G$ ($q\ge3$).
--
--   Differences from the source:
--   - encoding: Hilbert space $H$ and $H^{\otimes q}$ → $\ell^2(\iota)$ and $\ell^2(\mathrm{Fin}\,q\to\iota)$, copies 0-based, projectors given by their closed ranges; reason: every Hilbert space has an orthonormal basis; same instances
--   - encoding: Haar averages of copy rotations $\Gamma(I_n\otimes O)$ → the projectors onto the vectors unchanged by the rotations, written through Bargmann functions ($F(z)\mapsto F(zO)$); reason: the Haar average of a unitary representation is the projector onto its fixed vectors ((C.10), (F.11)-(F.12)); Bargmann functions determine vectors
--   - encoding: closest target and deviation as in (D.10) → `IsClosestExpansion T ψ g η d`; reason: the definition (D.10)-(D.11)
-- source:
--   arXiv:2609.40270v1, Eq. (D.101) (Table V coefficients), p. 35

import Definitions.hex_1d.hex_1d.Def_GaussFlowTest_Boson
import Definitions.hex_6f.hex_64.Def_GaussFlowTest_Fermion

namespace GaussFlowTest

open GaussTesting FermiCap.Gaussian Asymptotics
/-- **Eq. (D.101)** with Table V (p. 27), arXiv:2609.40270v1, p. 35.
The projectors of Definition D.8 are perfectly complete, and for a closest target `g` and unit
deviation `η` as in (D.10) (for `G_F^σ`, an input of parity `σ`),
`‖(I − P_{T,q}) D(g^{⊗q})[η]‖² ≥ λ_{T,q}` with `λ = q(q−1)/(q+2)` for `G_F^σ, G_F, G0`,
`q(q−1)/(q+1)` for `S`, `q − 1` for `C` (all `q ≥ 2`) and `(q−1)(q−2)/q` for `G` (`q ≥ 3`). -/
theorem eq_D_101 (n q : ℕ) (hq : 2 ≤ q) :
    (PerfectlyComplete (testGFq n q) (Gf n) ∧ PerfectlyComplete (testSq n q) (slaterSet n) ∧
      PerfectlyComplete (testG0q n q) (Gb0 n) ∧ PerfectlyComplete (testCq n q) (Coh n) ∧
      (3 ≤ q → PerfectlyComplete (testGq n q) (Gb n))) ∧
    (∀ (σ : Fin 2) (ψ g η : Ell2 (Qubits n)) (d : ℝ), ψ ∈ paritySector n σ →
      IsClosestExpansion (GFsig n σ) ψ g η d →
      (q : ℝ) * (q - 1) / (q + 2) ≤ rejNorm (testGFq n q) (dTensor q g η)) ∧
    (∀ (ψ g η : Ell2 (Qubits n)) (d : ℝ), IsClosestExpansion (Gf n) ψ g η d →
      (q : ℝ) * (q - 1) / (q + 2) ≤ rejNorm (testGFq n q) (dTensor q g η)) ∧
    (∀ (ψ g η : Ell2 (Qubits n)) (d : ℝ), IsClosestExpansion (slaterSet n) ψ g η d →
      (q : ℝ) * (q - 1) / (q + 1) ≤ rejNorm (testSq n q) (dTensor q g η)) ∧
    (∀ (ψ g η : Ell2 (Fin n → ℕ)) (d : ℝ), IsClosestExpansion (Coh n) ψ g η d →
      (q : ℝ) - 1 ≤ rejNorm (testCq n q) (dTensor q g η)) ∧
    (∀ (ψ g η : Ell2 (Fin n → ℕ)) (d : ℝ), IsClosestExpansion (Gb0 n) ψ g η d →
      (q : ℝ) * (q - 1) / (q + 2) ≤ rejNorm (testG0q n q) (dTensor q g η)) ∧
    (3 ≤ q → ∀ (ψ g η : Ell2 (Fin n → ℕ)) (d : ℝ), IsClosestExpansion (Gb n) ψ g η d →
      ((q : ℝ) - 1) * (q - 2) / q ≤ rejNorm (testGq n q) (dTensor q g η)) := by sorry

end GaussFlowTest
