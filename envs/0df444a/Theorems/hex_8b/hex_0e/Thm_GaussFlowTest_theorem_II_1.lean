-- Prove2me | Theorems.hex_8b.hex_0e.Thm_GaussFlowTest_theorem_II_1
-- name    : GaussFlowTest.theorem_II_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:47:35.597382+00:00
-- url     : https://prove2.me/theorems/8b0edafd-ad43-5708-9919-f8a04f97f763
-- title:
--   Theorem II.1 — perfectly complete Gaussianity tests with $O(\varepsilon^{-2}\log(1/\delta))$ copies, independent of the number of modes (2-copy blocks for fermions, 3-copy blocks for bosons)
-- statement:
--   There is a constant $C>0$ such that for every number of modes $n$, every $0<\varepsilon\le1$ and every $0<\delta\le1/2$ there is a test on blocks of two copies of an $n$-mode fermionic state — one two-outcome measurement on $H^{\otimes2}$ repeated on $M$ independent blocks, followed by a decision on the outcomes, with $2M\le C\varepsilon^{-2}\log(1/\delta)$ — that accepts every pure fermionic Gaussian state (either parity) with probability $1$ and rejects every unit $\psi$ of the Fock space with $d_{G_F}(\psi)\ge\varepsilon$ with probability at least $1-\delta$. The same holds for pure bosonic Gaussian states (arbitrary squeezing and displacement) on $\ell^2(\mathbb N^n)$ with blocks of three copies ($3M\le C\varepsilon^{-2}\log(1/\delta)$), with no energy, photon-number or moment assumption on $\psi$.
--
--   Differences from the source:
--   - reading: $O(\varepsilon^{-2}\log(1/\delta))$ copies, for every $\delta$ → one constant $C$ per family, chosen before $n,\varepsilon,\delta$, for $0<\varepsilon\le1$ and $0<\delta\le1/2$; reason: read literally over all $\delta\in(0,1)$ the bound fails as $\delta\to1$ for every $C$ (rejecting a far input needs at least one copy while $C\varepsilon^{-2}\log(1/\delta)\to0$); a constant upper bound on $\delta$ is the standard reading
--   - encoding: a test of repeated measurements on independent blocks → the published `GaussTesting.BlockTester` (one effect on $H^{\otimes k}$, $M$ rounds, deterministic decision on the outcome string; acceptance probability computed from independent rounds); reason: the block structure of the source
-- source:
--   arXiv:2609.40270v1, Theorem II.1, p. 3

import Definitions.hex_1d.hex_1d.Def_GaussFlowTest_Boson
import Definitions.hex_6f.hex_64.Def_GaussFlowTest_Fermion
import Definitions.hex_fe.hex_c3.Def_GaussFlowTest_Testers
import Definitions.hex_a3.hex_0c.Def_GaussTesting_BlockTester

namespace GaussFlowTest

open GaussTesting FermiCap.Gaussian Asymptotics
/-- **Theorem II.1** (non-tolerant testing of Gaussian states), arXiv:2609.40270v1, p. 3.
For pure fermionic Gaussian states (both parities, `n`-mode Fock space `ℂ^{2ⁿ}`) and for pure bosonic
Gaussian states (`ℓ²(ℕⁿ)`, arbitrary squeezing and displacement, no energy assumption) there is a
test that accepts every `ψ ∈ G` with certainty and rejects every unit `ψ` with `d_G(ψ) ≥ ε` with
probability at least `1 − δ`, using `O(ε⁻² log(1/δ))` copies independently of the number of modes;
it repeats one measurement on independent blocks of two copies (fermions) or three copies (bosons).

**Formalization Note.** `O(·)` is one constant `C` per family chosen before `n`, `ε`, `δ`; the range is
`0 < ε ≤ 1`, `0 < δ ≤ 1/2` (declared reading). A block tester (published `GaussTesting.BlockTester`)
applies one effect on `H^{⊗2}` (resp. `H^{⊗3}`) to `M` independent blocks and decides from the
outcome string; it uses `2M` (resp. `3M`) copies. -/
theorem theorem_II_1 :
    (∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (ε δ : ℝ), 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 / 2 →
      ∃ T : BlockTester (Qubits n) 2,
        (∀ g ∈ Gf n, T.acceptProb g = 1) ∧
        (∀ ψ : Ell2 (Qubits n), ‖ψ‖ = 1 → ε ≤ distTo ψ (Gf n) → T.acceptProb ψ ≤ δ) ∧
        ((2 * T.rounds : ℕ) : ℝ) ≤ C * (ε ^ 2)⁻¹ * Real.log (1 / δ)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (ε δ : ℝ), 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 / 2 →
      ∃ T : BlockTester (Fin n → ℕ) 3,
        (∀ g ∈ Gb n, T.acceptProb g = 1) ∧
        (∀ ψ : Ell2 (Fin n → ℕ), ‖ψ‖ = 1 → ε ≤ distTo ψ (Gb n) → T.acceptProb ψ ≤ δ) ∧
        ((3 * T.rounds : ℕ) : ℝ) ≤ C * (ε ^ 2)⁻¹ * Real.log (1 / δ)) := by sorry

end GaussFlowTest
