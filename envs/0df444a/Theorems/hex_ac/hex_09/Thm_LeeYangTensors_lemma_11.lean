-- Prove2me | Theorems.hex_ac.hex_09.Thm_LeeYangTensors_lemma_11
-- name    : LeeYangTensors.lemma_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:47:47.357611+00:00
-- url     : https://prove2.me/theorems/ac0956c6-1084-59cb-b290-0f7ada5ef1b8
-- title:
--   Lemma 11: exact Lee-Yang radius of $e^{-\beta H_s}$ on one edge (corrected: formula (67) rewritten to be defined at $s=0$)
-- statement:
--   Let $n=2$, let the interaction graph be a single edge, and let $H_s=-|\phi_s\rangle\langle\phi_s|$ with $|\phi_s\rangle=|00\rangle+s|11\rangle$, where $0\le s<1$. Let $\beta\ge0$ and
--
--   $$
--   r=\left(\frac{1+s^2e^{-\beta(1+s^2)}}{s^2+e^{-\beta(1+s^2)}}\right)^{1/4},
--   $$
--
--   which for $s>0$ equals the paper's $r=\frac1{\sqrt s}\left(\frac{1+s^2e^{-\beta(1+s^2)}}{1+s^{-2}e^{-\beta(1+s^2)}}\right)^{1/4}$ of Eq. (67). Then:
--
--   1. $e^{-\beta H_s}\in LY(r)$;
--   2. $r>1$ whenever $\beta>0$;
--   3. $e^{-\beta H_s}\notin LY(r')$ for every $r'>r$.
--
--   So the radius $r$ is exact; it grows with $\beta$ and tends to $1/\sqrt s$ as $\beta\to\infty$.
--
--   Differences from the source:
--   - correction: r = (1/√s)((1 + s²e^{−β(1+s²)})/(1 + s^{−2}e^{−β(1+s²)}))^{1/4} (Eq. (67)) → r = ((1 + s²e^{−β(1+s²)})/(s² + e^{−β(1+s²)}))^{1/4}; reason: notation repair: (67) is undefined at s = 0, which the standing assumption 0 ≤ s < 1 allows; the two expressions are algebraically equal for s > 0 and the new one is the paper's own Eq. (69) after substituting ε. No case is excluded
--   - reading: β not restricted in Lemma 11 → 0 ≤ β; reason: the proof notes ε ≥ 0, i.e. β ≥ 0; β is an inverse temperature (Fact 1)
--   - reading: 0 ≤ s < 1 (standing from Section 5.4) → hypotheses 0 ≤ s and s < 1; reason: standing assumption stated on p. 20 just before the lemma
-- source:
--   Wong, Bravyi, Gosset, Liu, Lee-Yang tensors and Hamiltonian complexity, arXiv:2602.03605v1, Lemma 11, Eq. (67), p. 20 (proof pp. 20-21, Eq. (69))

import Mathlib
import Definitions.hex_d7.hex_0b.Def_LeeYangTensors_Basic
import Definitions.hex_71.hex_02.Def_LeeYangTensors_Qubit
import Definitions.hex_1c.hex_bb.Def_LeeYangTensors_Hamiltonians

namespace LeeYangTensors

theorem lemma_11 (s β : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) (hβ : 0 ≤ β) (r : ℝ)
    (hr : r = ((1 + s ^ 2 * Real.exp (-β * (1 + s ^ 2)))
        / (s ^ 2 + Real.exp (-β * (1 + s ^ 2)))) ^ ((1 : ℝ) / 4)) :
    IsLY r (opTensor (expNeg β (eprLikeHam (⊤ : SimpleGraph (Fin 2)) s))) ∧
      (0 < β → 1 < r) ∧
      ∀ r' : ℝ, r < r' → ¬ IsLY r' (opTensor (expNeg β (eprLikeHam (⊤ : SimpleGraph (Fin 2)) s))) := by sorry

end LeeYangTensors
