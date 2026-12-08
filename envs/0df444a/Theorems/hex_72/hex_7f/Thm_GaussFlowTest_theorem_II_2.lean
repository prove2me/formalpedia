-- Prove2me | Theorems.hex_72.hex_7f.Thm_GaussFlowTest_theorem_II_2
-- name    : GaussFlowTest.theorem_II_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:48:03.019203+00:00
-- url     : https://prove2.me/theorems/727f2d01-82ea-57c4-8c89-883e7c56545d
-- title:
--   Theorem II.2 — tolerant Gaussianity testing with $O((\varepsilon_B-\varepsilon_A)^{-2}\log(1/\delta))$ copies when $\varepsilon_B>(1+\eta)\varepsilon_A$, $\varepsilon_A\le c\eta$
-- statement:
--   For pure fermionic Gaussian states, and for pure bosonic Gaussian states, there are universal constants $c>0$ and $C>0$ such that for every $n$, all $0\le\varepsilon_A<\varepsilon_B\le1$ and $0<\eta\le1$ with $\varepsilon_B>(1+\eta)\varepsilon_A$ and $\varepsilon_A\le c\eta$, and every $0<\delta\le1/2$, there is a test on $N\le C(\varepsilon_B-\varepsilon_A)^{-2}\log(1/\delta)$ copies (a two-outcome measurement on $H^{\otimes N}$) that accepts every unit $\psi$ with $d_G(\psi)\le\varepsilon_A$ with probability at least $1-\delta$ and accepts every unit $\psi$ with $d_G(\psi)\ge\varepsilon_B$ with probability at most $\delta$.
--
--   Differences from the source:
--   - reading: $O((\varepsilon_B-\varepsilon_A)^{-2}\log(1/\delta))$, for every $\delta$ → constants $c$, $C$ chosen before $n$ and the thresholds, $0<\delta\le1/2$; reason: as for Theorem II.1, the literal reading fails as $\delta\to1$
--   - encoding: 'there exists a test' → an effect $0\le E\le I$ on $H^{\otimes N}$ (published `GaussTesting.Supplement.IsCopyTester`); reason: every measurement on $N$ copies with a binary output is such an effect (Naimark)
-- source:
--   arXiv:2609.40270v1, Theorem II.2, p. 3

import Definitions.hex_1d.hex_1d.Def_GaussFlowTest_Boson
import Definitions.hex_6f.hex_64.Def_GaussFlowTest_Fermion
import Definitions.hex_fe.hex_c3.Def_GaussFlowTest_Testers

namespace GaussFlowTest

open GaussTesting FermiCap.Gaussian Asymptotics
/-- **Theorem II.2** (tolerant testing of Gaussian states), arXiv:2609.40270v1, p. 3.
For pure fermionic and for pure bosonic Gaussian states there is a universal `c > 0` such that for
`0 ≤ ε_A < ε_B ≤ 1` and `0 < η ≤ 1` with `ε_B > (1 + η)ε_A` and `ε_A ≤ cη`, a test on
`O((ε_B − ε_A)⁻² log(1/δ))` copies, independent of the number of modes, distinguishes
`d_G(ψ) ≤ ε_A` from `d_G(ψ) ≥ ε_B` with success probability at least `1 − δ`.

**Formalization Note.** A test on `N` copies is an effect `0 ≤ E ≤ I` on `H^{⊗N}` (published
`GaussTesting.Supplement.IsCopyTester`: accept `≥ 1 − δ` near, `≤ δ` far). `c` and the `O(·)` constant
`C` are chosen before `n` and the thresholds; `0 < δ ≤ 1/2` (declared reading). -/
theorem theorem_II_2 :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) (εA εB η δ : ℝ), 0 ≤ εA → εA < εB → εB ≤ 1 → 0 < η →
      η ≤ 1 → (1 + η) * εA < εB → εA ≤ c * η → 0 < δ → δ ≤ 1 / 2 →
      ∃ (N : ℕ) (E : Ell2 (Fin N → Qubits n) →L[ℂ] Ell2 (Fin N → Qubits n)),
        (N : ℝ) ≤ C * ((εB - εA) ^ 2)⁻¹ * Real.log (1 / δ) ∧
        GaussTesting.Supplement.IsCopyTester (Gf n) N E εA εB δ) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) (εA εB η δ : ℝ), 0 ≤ εA → εA < εB → εB ≤ 1 → 0 < η →
      η ≤ 1 → (1 + η) * εA < εB → εA ≤ c * η → 0 < δ → δ ≤ 1 / 2 →
      ∃ (N : ℕ) (E : Ell2 (Fin N → Fin n → ℕ) →L[ℂ] Ell2 (Fin N → Fin n → ℕ)),
        (N : ℝ) ≤ C * ((εB - εA) ^ 2)⁻¹ * Real.log (1 / δ) ∧
        GaussTesting.Supplement.IsCopyTester (Gb n) N E εA εB δ) := by sorry

end GaussFlowTest
