-- Prove2me | Theorems.hex_5f.hex_5e.Thm_ZeroCapacityChannels_q1_q_gap_unbounded
-- name    : ZeroCapacityChannels.q1_q_gap_unbounded
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:47:08.057352+00:00
-- url     : https://prove2.me/theorems/5f5e41c8-350f-503c-8f58-037d85598f13
-- title:
--   Main result — arbitrarily large gap between $Q^{(1)}$ and $Q$: for every $K$ some channel has $Q^{(1)}(M)=0$ and $Q(M)>K$
-- statement:
--   For every real number $K$ there is a finite-dimensional quantum channel $M$ with
--   $$Q^{(1)}(M)=0\qquad\text{and}\qquad Q(M)>K :$$
--   there exist channels with zero coherent information whose quantum capacity is arbitrarily large.
--
--   Differences from the source:
--   - encoding: channels M (finite-dimensional, as built on SOM p. 6) → M : QChannel (Fin m) (Fin n) for some m, n; reason: every finite-dimensional channel is, up to a choice of bases, of this type
--   - reading: Q(N), 'the best known expression … the regularization of Q(1)': Q(N) = lim_n (1/n) Q(1)(N^{×n}) → Q N := sup_{n≥1} Q1(N^{⊗n})/n, with Q1 the supremum of Ic over input density matrices; reason: the paper uses the regularized formula (refs 8-10) and never the operational definition; the sequence is superadditive, so the limit equals the supremum (Fekete)
--   - encoding: a quantum channel N with input A, output B and environment E → WildeQIT.QChannel Kraus family (finite index ι, Σ K†K = I); E is the Kraus index of the Kraus-built Stinespring isometry Σ_k K_k ⊗ |k⟩; reason: every finite-dimensional channel has a Kraus form, and all Stinespring environments give the same entropies; same instances
-- source:
--   Smith, Yard, Quantum Communication With Zero-Capacity Channels, arXiv:0807.4935v2, Main result: arbitrarily large gap between Q(1) and Q (SOM p. 6)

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
import Definitions.hex_a2.hex_5c.Def_ZeroCapacityChannels_measureRoute

/-!
Smith, Yard, arXiv:0807.4935v2, SOM p. 6 (PDF 20), "Arbitrarily large gap between `Q^(1)` and
`Q`": "Our work shows that this is not true, as there exist channels `M` with `Q^(1)(M) = 0` for
which the actual capacity can be arbitrarily large. … By replacing `N_H` in the above discussion
with `n` instances of `N_H`, and similarly for `A_e`, this violation can be made arbitrarily
large." Main text p. 7: "We also find (20) channels with an arbitrarily large gap between
`Q^(1)` … and the quantum capacity."
-/

namespace ZeroCapacityChannels

/-- **Main result (SOM p. 6): arbitrarily large gap between `Q^(1)` and `Q`.** For every real
`K` there is a finite-dimensional channel `M` (input `Fin m`, output `Fin n`) with
`Q^(1)(M) = 0` and `Q(M) > K`. -/
theorem q1_q_gap_unbounded (K : ℝ) :
    ∃ (m n : ℕ) (M : WildeQIT.QChannel (Fin m) (Fin n)), Q1 M = 0 ∧ K < Q M := by sorry

end ZeroCapacityChannels
