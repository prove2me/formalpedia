-- Prove2me | Theorems.hex_a2.hex_48.Thm_ChoiAlmostIID_corollary_2
-- name    : ChoiAlmostIID.corollary_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:59.585587+00:00
-- url     : https://prove2.me/theorems/a2482e98-d3d9-5513-ae52-10d461959a49
-- title:
--   Corollary 2 — a code of distance $\ge2t+1$ corrects all $t$-qubit errors $\mathcal E^{(N)}_t$
-- statement:
--   An $((N,K,d))$ QECC corrects any $t$-qubit error for $t\le\lfloor(d-1)/2\rfloor$. Equivalently: if $U:\mathcal H_M\to(\mathbb C^2)^{\otimes N}$ is an encoding isometry whose code space $\mathcal C=\mathrm{Image}(U)$ has distance $d(\mathcal C)\ge2t+1$ (Definition 9), then $(U,\mathcal E^{(N)}_t)$ is a QECC (Definition 8): there is a recovery channel $\mathcal R$ with $\mathcal R(EU|\psi\rangle\langle\psi|U^\dagger E^\dagger)=c_E|\psi\rangle\langle\psi|$ for every $E\in\mathcal E^{(N)}_t=\operatorname{span}\{E:\mathrm{wt}(E)\le t\}$ and every state $|\psi\rangle$.
--
--   Differences from the source:
--   - encoding: ((N, K, d)) QECC with t <= floor((d-1)/2) → encoding isometry U from a nonempty finite-dimensional M with (2t+1 : N-infinity) <= d(Image U); reason: for the distance d >= 1 the two conditions are equivalent; the distance is N-infinity valued (min of an empty set is infinity, e.g. K = 1)
--   - reading: constant c_E in (C3) → one constant per error E, chosen before the state psi; reason: the subscript E in c_E (Definition 8); this is the Knill-Laflamme notion the proof invokes
--   - reading: credited to [36, Corollary 2.8] → stated as this paper's result; reason: the paper restates it and gives its proof via Theorem 3 (Knill-Laflamme), p. 37
-- source:
--   arXiv:2610.00442v1, Corollary 2, p. 37

import Mathlib
import Definitions.hex_c0.hex_27.Def_ChoiAlmostIID_QECC

open Matrix Filter Topology
open scoped ComplexOrder ENNReal

namespace ChoiAlmostIID

/-- Corollary 2, p. 37: an `((N, K, d))` QECC corrects any `t`-qubit error for `t ≤ ⌊(d − 1)/2⌋`;
equivalently, if the code space of the encoding isometry `U` has distance `d(𝒞) ≥ 2t + 1`, then
`(U, ℰ^{(N)}_t)` is a QECC (Definition 8). -/
theorem corollary_2 {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (N t : ℕ)
    (U : Matrix (Fin N → Fin 2) M ℂ) (hU : IsIsometry U)
    (hd : ((2 * t + 1 : ℕ) : ℕ∞) ≤ codeDistance U) :
    IsQECC U (errSpace (Fin N) t : Set (Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)) := by sorry

end ChoiAlmostIID
