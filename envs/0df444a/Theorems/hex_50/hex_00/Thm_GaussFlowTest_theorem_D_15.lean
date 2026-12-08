-- Prove2me | Theorems.hex_50.hex_00.Thm_GaussFlowTest_theorem_D_15
-- name    : GaussFlowTest.theorem_D_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:48:36.762784+00:00
-- url     : https://prove2.me/theorems/5000e167-9278-5a71-bf52-c6c6571f2884
-- title:
--   Theorem D.15 — every $(a,b)$ tolerant tester needs $N\ge\log\frac1{4\delta(1-\delta)}/(-\log\cos^2(\arcsin b-\arcsin a))=\Omega((b-a)^{-2}\log(1/\delta))$ copies
-- statement:
--   There is a universal $c>0$ such that, for each family and mode sector admitting an example of Lemma D.14 ($G_F$, $G_F^\sigma$ with inputs of parity $\sigma$, $S$, and the two-particle Slater determinants $S_2$ with two-particle inputs, on $n\ge4$ modes; $G_0$, $C$, $G$ and the vacuum family $\{e^{i\theta}\Omega\}$ on $n\ge1$ modes), all $0\le a<b\le1/5$, $0<\delta<1/2$, every $N$ and every effect $0\le E\le I$ on $H^{\otimes N}$ (arbitrary joint, adaptive and randomized measurements) that accepts every unit input with $d_T\le a$ with probability $\ge1-\delta$ and every unit input with $d_T\ge b$ with probability $\le\delta$: $N\cdot(-\log\cos^2(\arcsin b-\arcsin a))\ge\log(1/[4\delta(1-\delta)])$ (D.158), and for $0<\delta\le1/4$, $N\ge c(b-a)^{-2}\log(1/\delta)$ (D.159).
--
--   Differences from the source:
--   - reading: 'a family and mode sector admitting an example in Lemma D.14' → the rows of the Lemma D.14 table ($G_F$, $G_F^\sigma$, $S$, $G_0$, the vacuum family, $C$, $G$) and the two-particle sector of the Slater example (p. 43, 'The Slater example lies in the two-particle sector'), with $n\ge4$ fermionic modes and $n\ge1$ bosonic modes; for $G_F^\sigma$ (resp. $S_2$) the tester is required only on parity-$\sigma$ (resp. two-particle) inputs; reason: the families, sectors and mode counts of the Lemma D.14 examples (p. 43: 'Adding vacuum modes extends these examples to all fermionic mode counts n ≥ 4 and bosonic counts n ≥ 1')
--   - encoding: (D.158) as a quotient → multiplied out by the positive denominator; reason: $0<\arcsin b-\arcsin a<\pi/2$ makes $-\log\cos^2(\cdot)>0$
--   - encoding: arbitrary joint, adaptive and randomized measurements on $N$ copies → an effect on $H^{\otimes N}$ (`IsCopyTesterOn`); reason: Naimark dilation
-- source:
--   arXiv:2609.40270v1, Theorem D.15, p. 42

import Definitions.hex_1d.hex_1d.Def_GaussFlowTest_Boson
import Definitions.hex_6f.hex_64.Def_GaussFlowTest_Fermion
import Definitions.hex_fe.hex_c3.Def_GaussFlowTest_Testers

namespace GaussFlowTest

open GaussTesting FermiCap.Gaussian Asymptotics
/-- **Theorem D.15** (copy lower bound), arXiv:2609.40270v1, p. 42.
For a family and mode sector admitting an example of Lemma D.14 (`G_F`, `G_F^σ` with parity-`σ`
inputs, `S`, and the two-particle Slater determinants `S₂` with two-particle inputs: `n ≥ 4` modes;
`G0`, `C`, `G` and the vacuum family `{e^{iθ}Ω}`: `n ≥ 1`), `0 ≤ a < b ≤ 1/5` and `0 < δ < 1/2`, every
`(a, b)` tolerant test on `N` copies with each error at most `δ` (any effect on `H^{⊗N}`: joint,
adaptive and randomized measurements) satisfies
`N ≥ log(1/[4δ(1 − δ)]) / (−log cos²(arcsin b − arcsin a))` (D.158), written multiplied out; and for
`0 < δ ≤ 1/4`, `N ≥ c (b − a)⁻² log(1/δ)` with a universal `c > 0` (D.159). -/
theorem theorem_D_15 :
    ∃ c : ℝ, 0 < c ∧
    (∀ (n : ℕ), 4 ≤ n → ∀ (T S : Set (Ell2 (Qubits n))),
      ((T = Gf n ∧ S = Set.univ) ∨ (∃ σ : Fin 2, T = GFsig n σ ∧ S = paritySector n σ) ∨
        (T = slaterSet n ∧ S = Set.univ) ∨ (T = slaterK n 2 ∧ S = numberSector n 2)) →
      ∀ a b δ : ℝ, 0 ≤ a → a < b → b ≤ 1 / 5 → 0 < δ → δ < 1 / 2 →
      ∀ (N : ℕ) (E : Ell2 (Fin N → Qubits n) →L[ℂ] Ell2 (Fin N → Qubits n)),
        IsCopyTesterOn S T N E a b δ →
        Real.log (1 / (4 * δ * (1 - δ))) ≤
            N * (-Real.log (Real.cos (Real.arcsin b - Real.arcsin a) ^ 2)) ∧
          (δ ≤ 1 / 4 → c * ((b - a) ^ 2)⁻¹ * Real.log (1 / δ) ≤ N)) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ T : Set (Ell2 (Fin n → ℕ)), (T = Gb0 n ∨ T = Coh n ∨ T = Gb n ∨
        T = phaseOrbit (bvac n)) →
      ∀ a b δ : ℝ, 0 ≤ a → a < b → b ≤ 1 / 5 → 0 < δ → δ < 1 / 2 →
      ∀ (N : ℕ) (E : Ell2 (Fin N → Fin n → ℕ) →L[ℂ] Ell2 (Fin N → Fin n → ℕ)),
        IsCopyTesterOn Set.univ T N E a b δ →
        Real.log (1 / (4 * δ * (1 - δ))) ≤
            N * (-Real.log (Real.cos (Real.arcsin b - Real.arcsin a) ^ 2)) ∧
          (δ ≤ 1 / 4 → c * ((b - a) ^ 2)⁻¹ * Real.log (1 / δ) ≤ N)) := by sorry

end GaussFlowTest
