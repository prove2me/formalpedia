-- Prove2me | Theorems.hex_72.hex_e5.Thm_DiasRalphCVRepeater_repeater_beats_bare_channel
-- name    : DiasRalphCVRepeater.repeater_beats_bare_channel
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:24.615665+00:00
-- url     : https://prove2.me/theorems/72e51d62-0921-5c82-ba39-73afad0664dd
-- title:
--   Repeater eventually beats the bare channel, eq. (6)
-- statement:
--   For every channel transmission $\eta\in(0,1)$ and every one-iteration success probability $P\in(0,1]$ there is $K$ such that, for every $k\ge K$ and $M=2^k$, the error-corrected channel sends a photon with higher probability than the bare channel:
--   $$\sqrt\eta\,P_M>\eta^M,\qquad\text{equivalently}\qquad P_M>\eta^{M-1/2},$$
--   where $P_M=P^{\log_2(2M)}=P^{k+1}$. In particular some number of links $M$ (a power of two) makes the repeater more efficient than the bare channel.
--
--   Differences from the source:
--   - generalization: (6) with P_M ≈ (2M)^{(N/2)log₂(χ⁴η)}, i.e. P ≈ (ηχ⁴)^{N/2} from the approximation (5) → P_M = P^{k+1} for every P ∈ (0,1]; reason: (5) is an approximation (not planned); for η, χ ∈ (0,1), N ≥ 1 the value (ηχ⁴)^{N/2} lies in (0,1], and by (4) P_M = (2M)^{log₂P}, so the paper's middle expression is the instance P = (ηχ⁴)^{N/2}
--   - generalization: 'there will always be an M at which the quantum repeater will be more efficient' → ∃ K, ∀ k ≥ K (every M = 2^k from some point on); reason: implies the existence of one such M
--   - reading: η, the transmission of a lossy channel segment → η ∈ (0,1); reason: the argument rests on 'the exponential scaling of the bare channel' η^M, which presupposes η < 1; at η = 1 the bare channel is lossless
-- source:
--   Dias, Ralph, Quantum Repeaters Using Continuous Variable Teleportation, arXiv:1611.02794v1, Repeater eventually beats the bare channel, eq. (6) (p. 3, unlabelled), p. 3

import Mathlib
import Definitions.hex_85.hex_46.Def_DiasRalphCVRepeater_RepeaterModel

namespace DiasRalphCVRepeater

/-- arXiv:1611.02794v1, eq. (6) (p. 3): for every channel transmission `η ∈ (0,1)` and every
one-iteration success probability `P ∈ (0,1]` there is `K` such that for every `k ≥ K`, with
`M = 2^k` links, the error-corrected channel delivers a photon with higher probability than the
bare channel, `√η P_M > η^M`; equivalently `P_M > η^{M − 1/2}`. -/
theorem repeater_beats_bare_channel (η P : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (hP0 : 0 < P)
    (hP1 : P ≤ 1) :
    ∃ K : ℕ, ∀ k ≥ K,
      Real.sqrt η * repeaterSuccess P k > η ^ links k ∧
      repeaterSuccess P k > η ^ ((links k : ℝ) - 1 / 2) := by sorry

end DiasRalphCVRepeater
