-- Prove2me | Theorems.hex_b2.hex_9d.Thm_ZeroCapacityChannels_nh4_private_information_bound
-- name    : ZeroCapacityChannels.nh4_private_information_bound
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:45:33.287912+00:00
-- url     : https://prove2.me/theorems/b29d7f8a-0a0e-584f-a1fc-92061910c445
-- title:
--   Private-information bound for the printed $N_H^{(4)}$ (corrected: refuted as printed: not PPT and $I(X;B)-I(X;E)<0$; bound typo $1+h(q)\to 1-h(q)$) — two rank-two states, $1-h(q)>0.02$
-- statement:
--   Let $N_H^{(4)}$ be the channel with the six Kraus matrices printed on SOM p. 4, with $q=\sqrt2/(1+\sqrt2)$, and take the printed ensemble of two equiprobable states $\rho^A_x=|x\rangle\langle x|^{A_1}\otimes\tfrac12I^{A_2}$. Then:
--   1. the Choi matrix of $N_H^{(4)}$ does not have positive partial transpose, so $N_H^{(4)}$ is not a Horodecki channel (in particular not a private Horodecki channel);
--   2. both states of the ensemble have rank two;
--   3. on this ensemble $I(X;B)-I(X;E)<0$;
--   4. $1-h(q)=1+q\log_2q+(1-q)\log_2(1-q)>0.02$.
--
--   **Source note** The page claims that $N_H^{(4)}$ is a private Horodecki channel and that the ensemble gives $I(X;B)-I(X;E)\ge 1-h(q)>0.02$, hence $P(N_H^{(4)})>0.02$. For the printed Kraus list both claims are false (DISPROOF.md), and this item states the refutation. The partial transpose of the Choi matrix has zero diagonal entries at the basis vectors $|10\rangle_A|01\rangle_B$ and $|11\rangle_A|00\rangle_B$ and the entry $q/2=1-1/\sqrt2$ between them, so a $2\times2$ principal minor equals $-q^2/4<0$. On the ensemble, $I(X;B)-I(X;E)\approx-0.144$. Whether $P(N_H^{(4)})>0.02$ holds by some other ensemble is left open (HARD.md); the page derives it only from this ensemble.
--
--   Differences from the source:
--   - correction: N_H^(4) is a private Horodecki channel and the printed ensemble gives I(X;B) − I(X;E) ≥ 1 − h(q) > 0.02, so P(N_H^(4)) > 0.02 → ¬ IsPPTChannel NH4 and privInfoEnsemble NH4 nh4Ensemble < 0; reason: refuted as printed: the partial-transposed Choi matrix has a 2×2 principal minor [[0, q/2], [q/2, 0]] with determinant −q²/4 < 0 (smallest eigenvalue −(1 − 1/√2)), and the printed ensemble gives I(X;B) − I(X;E) ≈ −0.144 (DISPROOF.md); P(N_H^(4)) > 0.02, which the page obtains only from this ensemble, is not stated (HARD.md)
--   - correction: I(X;B) − I(X;E) ≥ 1 − q log₂ q − (1 − q) log₂(1 − q) > 0.02 → 0.02 < 1 + q log₂ q + (1 − q) log₂(1 − q), i.e. 1 − h(q) > 0.02; reason: sign typo: the printed value is 1 + h(q) ≈ 1.979 > 1, impossible since I(X;B) ≤ H(X) = 1 for a binary X; 1 − h(q) ≈ 0.0213 is the value that makes '> 0.02' hold, and half of it, ≈ 0.0107, matches the paper's '> 0.01' (SOM p. 2) and its threshold 0.0041 = ½(1 − h(q))/(log₂ 6 + ½(1 − h(q))) (SOM p. 6)
--   - encoding: N_H^(4) given by six Kraus matrices on A = A1A2, N(ρ) = Σ_k N_k ρ N_k† → NH4 : QChannel (Fin 2 × Fin 2) (Fin 2 × Fin 2), Kraus index Fin 6, first tensor factor on A1; reason: literal transcription of the printed list
--   - reading: 'an ensemble with two rank-two states' → explicit conclusion clause rank ρ_x = 2; reason: the page's description of the ensemble
--   - encoding: a quantum channel N with input A, output B and environment E → WildeQIT.QChannel Kraus family (finite index ι, Σ K†K = I); E is the Kraus index of the Kraus-built Stinespring isometry Σ_k K_k ⊗ |k⟩; reason: every finite-dimensional channel has a Kraus form, and all Stinespring environments give the same entropies; same instances
-- source:
--   Smith, Yard, Quantum Communication With Zero-Capacity Channels, arXiv:0807.4935v2, Four-dimensional private Horodecki channel: private-information bound (SOM p. 4)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_06.hex_80.Def_ZeroCapacityChannels_Basics
import Definitions.hex_23.hex_a8.Def_ZeroCapacityChannels_coherentInfo
import Definitions.hex_2f.hex_e5.Def_ZeroCapacityChannels_privateInfo
import Definitions.hex_b9.hex_bd.Def_ZeroCapacityChannels_IsSymmetricChannel
import Definitions.hex_19.hex_25.Def_ZeroCapacityChannels_QA
import Definitions.hex_2d.hex_fa.Def_ZeroCapacityChannels_halfErasure
import Definitions.hex_5a.hex_c4.Def_ZeroCapacityChannels_IsPPTChannel
import Definitions.hex_2d.hex_fc.Def_ZeroCapacityChannels_IsPrivateHorodecki
import Definitions.hex_4d.hex_88.Def_ZeroCapacityChannels_NH4

/-!
Smith, Yard, arXiv:0807.4935v2, SOM p. 4 (PDF 18): "A lower bound of 0.02 on the private capacity
`P(N_H^(4))` is obtained via the ensemble consisting of two equiprobable states
`ρ^A_x = |x⟩⟨x|^{A1} ⊗ ½ I^{A2}` because the state `ρ^{XBE}` resulting from putting `A` into the
channel `N_H^(4)` satisfies (3) `I(X; B) − I(X; E) ≥ 1 − q log₂ q − (1 − q) log₂(1 − q) > 0.02`."
SOM p. 2 (PDF 16): "The next section describes a private Horodecki channel (3) `N_H^(4)` with a
four-dimensional input and an ensemble with two rank-two states such that
`I(X; B) − I(X; E) > 0.02`." The printed bound `1 − q log₂ q − (1 − q) log₂(1 − q) = 1 + h(q)`
exceeds 1, impossible for a binary `X`; the intended bound is `1 − h(q) ≈ 0.0213`.
-/

namespace ZeroCapacityChannels

/-- **Private-information bound for `N_H^(4)` (SOM p. 4) — refuted as printed.** The page claims
that the printed channel `N_H^(4)` is a private Horodecki channel and that its printed ensemble of two
rank-two states gives `I(X;B) − I(X;E) ≥ 1 − h(q) > 0.02` (bound corrected from the printed
`1 + h(q)`). Both central claims are false for the printed Kraus list: its Choi matrix does not have
positive partial transpose (so it is not a Horodecki channel), and on the printed ensemble
`I(X;B) − I(X;E) < 0`. The two parts of the page that are true are kept: both states have rank two,
and `1 − h(q) = 1 + q log₂ q + (1 − q) log₂ (1 − q) > 0.02`, `q = √2/(1+√2)`. -/
theorem nh4_private_information_bound :
    ¬ IsPPTChannel NH4 ∧ (∀ x, (nh4Ensemble.ρ x).rank = 2) ∧
      privInfoEnsemble NH4 nh4Ensemble < 0 ∧
      (0.02 : ℝ) < 1 + nh4q * Real.logb 2 nh4q + (1 - nh4q) * Real.logb 2 (1 - nh4q) := by sorry

end ZeroCapacityChannels
