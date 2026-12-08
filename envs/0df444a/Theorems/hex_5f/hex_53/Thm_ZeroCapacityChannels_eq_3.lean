-- Prove2me | Theorems.hex_5f.hex_53.Thm_ZeroCapacityChannels_eq_3
-- name    : ZeroCapacityChannels.eq_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:40:47.940624+00:00
-- url     : https://prove2.me/theorems/5f53c154-ae9e-59d8-a3df-1ad28607721e
-- title:
--   Eq. (3) — half the private capacity is at most the assisted capacity, $\tfrac12P(\mathcal N)\le Q_A(\mathcal N)$
-- statement:
--   For every finite-dimensional quantum channel $\mathcal N$,
--   $$\tfrac12P(\mathcal N)\le Q_A(\mathcal N):$$
--   a channel's assisted capacity is at least half its private capacity. Here $P(\mathcal N)=\lim_n\tfrac1nP^{(1)}(\mathcal N^{\otimes n})$ is the private capacity, and $Q_A(\mathcal N)$ is the supremum of $Q(\mathcal N\otimes\mathcal S)$ over finite-dimensional symmetric channels $\mathcal S$.
--
--   Differences from the source:
--   - reading: P(N), 'shown (10) to equal the regularization of the private information' → P N := sup_{n≥1} P1(N^{⊗n})/n, with P1 the supremum over finite ensembles of any alphabet size; reason: the paper uses the regularized formula (ref 10); superadditivity makes the limit the supremum
--   - reading: Q_A(N) = Q(N × A) with A 'a symmetric channel of unbounded dimension (the strongest such channel)' → QA N := ⨆ over finite-dimensional symmetric channels S : Fin m → Fin n of Q(N ⊗ S), valued in EReal; reason: an unbounded-dimensional channel is not a finite-dimensional object; as the strongest symmetric channel A dominates every finite one and is their limit, so Q(N × A) is this supremum (Smith–Smolin–Winter); EReal makes the supremum the true least upper bound
--   - encoding: a quantum channel N with input A, output B and environment E → WildeQIT.QChannel Kraus family (finite index ι, Σ K†K = I); E is the Kraus index of the Kraus-built Stinespring isometry Σ_k K_k ⊗ |k⟩; reason: every finite-dimensional channel has a Kraus form, and all Stinespring environments give the same entropies; same instances
-- source:
--   Smith, Yard, Quantum Communication With Zero-Capacity Channels, arXiv:0807.4935v2, Eq. (3): ½P(N) ≤ QA(N) (p. 6)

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

/-!
Smith, Yard, arXiv:0807.4935v2, Eq. (3), p. 6 (PDF 6): "Our key tool is the following new
relationship between the capacities of any channel `N` (Fig. 4): `½ P(N) ≤ Q_A(N)`. (3) A
channel's assisted capacity is at least as large as half its private capacity."
-/

namespace ZeroCapacityChannels

/-- **Eq. (3), p. 6.** For every finite-dimensional channel `N`, `½ P(N) ≤ Q_A(N)`: the
regularized private capacity `P(N) = lim (1/n) P^(1)(N^{⊗n})` is at most twice the
symmetric-side-channel assisted capacity `Q_A(N) = sup_S Q(N ⊗ S)` (supremum over
finite-dimensional symmetric channels `S`, in `EReal`). -/
theorem eq_3 {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (N : WildeQIT.QChannel a b) :
    ((P N / 2 : ℝ) : EReal) ≤ QA N := by sorry

end ZeroCapacityChannels
