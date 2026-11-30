-- Prove2me | Theorems.hex_b8.hex_70.Thm_PauliMixedness_Randomized_Aux_good_level
-- name    : PauliMixedness.Randomized.Aux.good_level
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:54:13.337631+00:00
-- url     : https://prove2.me/theorems/b8706f49-607c-51a9-8765-53c929af9224
-- title:
--   A good level of Pauli bases with correlation-concentrated outcomes
-- statement:
--   Let $N\ge1$, $0<\varepsilon\le2$, and let $\rho$ be a density matrix with $\|\rho-\rho_{\rm mm}\|_1\ge\varepsilon$; write $r_P$ for the outcome distribution of measuring $\rho$ in setting $P$. Then there is a level $i\in[N]$ such that at least $3^N/(3^iN)$ settings $P$ admit a weight $w\in[N]$ with $3^i\le9N3^w$ for which $r_P$ is
--
--   $$\Big(\frac{\varepsilon^2}4,\;w,\;\frac{3^i}{9N3^w}\Big)\text{-wise correlated}.$$
--
--   This combines Lemma 2.2 with the weight pigeonhole in the proof of Theorem 1.1.
-- source:
--   Dharmavarapu, Acharya, Yu, Liu, Near-Optimal Mixedness Testing with Pauli Measurements, STOC 2027 submission #231, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/231.pdf, proof of Theorem 1.1, pp.16-17

import Definitions.hex_de.hex_e0.Def_PauliMixedness_Randomized_QuantumModel

namespace PauliMixedness.Randomized.Aux

open Classical in
/-- Proof of Theorem 1.1, p.17: for a state ε-far from maximally mixed there is a level
i ∈ [N] such that a 3^{-i}/N fraction of the Pauli bases P have an admissible weight w
(3^i ≤ 9N·3^w) at which the outcome distribution r_P is (ε²/4, w, 3^i/(9N·3^w))-wise
correlated. -/
theorem good_level (N : ℕ) (hN : 1 ≤ N) (ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 2)
    (ρ : Operator N) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (hfar : ε ≤ QAlgorithms.traceNorm (ρ - maximallyMixed N))
    (p : Setting N → PMF (Cube N)) (hp : ∀ P x, mass (p P) x = outcomeMass ρ P x) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ N ∧
      (3 : ℝ)^N / ((3 : ℝ)^i * N) ≤
        ((Finset.univ.filter (fun P : Setting N => ∃ w : ℕ, 1 ≤ w ∧ w ≤ N ∧
          (3 : ℝ)^i ≤ 9 * N * 3^w ∧
          WiseCorrelated (p P) (ε^2 / 4) w ((3 : ℝ)^i / (9 * N * 3^w)))).card : ℝ) := by sorry

end PauliMixedness.Randomized.Aux
