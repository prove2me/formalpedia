-- Prove2me | Theorems.hex_99.hex_64.Thm_AmortizedEnt_theorem_20
-- name    : AmortizedEnt.theorem_20
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:12:59.525691+00:00
-- url     : https://prove2.me/theorems/99641e16-9b41-5b66-8d86-70b907b5b185
-- title:
--   Theorem 20 — $P^\leftrightarrow(\mathcal N)\le E_R(R;B)_\omega+2\varepsilon\log_2|B|+g(\varepsilon)$ for $(\varepsilon,\omega_{RB})$-approximately teleportation-simulable channels
-- statement:
--   If a channel $\mathcal N_{A\to B}$ is $(\varepsilon,\omega_{RB})$-approximately teleportation-simulable — some channel $\mathcal M_{A\to B}$ that is exactly teleportation-simulable with resource state $\omega_{RB}$ has $\frac12\|\mathcal N-\mathcal M\|_\diamond\le\varepsilon$ — then its secret-key-agreement capacity satisfies
--   $$P^\leftrightarrow(\mathcal N_{A\to B})\le E_R(R;B)_\omega+2\varepsilon\log_2|B|+g(\varepsilon),\qquad g(\varepsilon)=(\varepsilon+1)\log_2(\varepsilon+1)-\varepsilon\log_2\varepsilon,$$
--   where $|B|$ is the dimension of the channel output. No range is imposed on $\varepsilon$ (as in Definition 19).
--
--   Differences from the source:
--   - encoding: finite-dimensional systems of nonzero dimension; quantum channels (CPTP maps) → finite nonempty index types; channels as finite normalized Kraus families (published WildeQIT.QChannel); reason: the same objects in finite dimension; Nonempty only excludes zero-dimensional spaces, which the paper never uses
--   - reading: ω_{RB} with Bob's share written B, and |B| the channel output dimension → Bob's share is a separate finite type Bres; |B| = card B of the channel output; reason: the paper writes B for both systems; Theorem 12 fixes |B| as the channel output dimension
--   - reading: an "(n, 2^{n(R−δ)}, ε) protocol" → an (n, K, ε) protocol with natural K ≥ 2^{n(R−δ)}; reason: 2^{n(R−δ)} is in general not an integer; this reading gives the largest capacity, so the upper bound keeps full strength
--   - reading: (n, K, ε) defined by criterion (3.11) for the purified protocol → criterion (3.13): F(ω_{K_AS_AK_BS_B}, γ) ≥ 1 − ε for a private state γ, shields arbitrary local outputs of the final LOCC channel; reason: the paper states (3.11) and (3.13) are fully equivalent; every purified protocol's shields are local outputs, so the class contains the paper's
--   - encoding: values in [0, +∞] (entanglement quantities, capacities) → EReal; reason: Lean convention; the same values
-- source:
--   E. Kaur, M. M. Wilde, Amortized entanglement of a quantum channel and approximately teleportation-simulable channels, arXiv:1707.07721v3, Theorem 20, p. 21 (PDF p. 21)

import Mathlib
import Definitions.hex_3c.hex_bf.Def_AmortizedEnt_EntMeasure
import Definitions.hex_37.hex_b4.Def_AmortizedEnt_Simulation
import Definitions.hex_f0.hex_71.Def_AmortizedEnt_Protocols

open Matrix
open scoped Kronecker ComplexOrder

namespace AmortizedEnt

/-- **Theorem 20** (arXiv:1707.07721v3, p. 21, Eq. (5.2)). If a channel `N_{A→B}` is
`(ε, ω_{RB})`-approximately teleportation-simulable, then its secret-key-agreement capacity obeys
`P^↔(N) ≤ E_R(R;B)_ω + 2ε log₂|B| + g(ε)`, `g(ε) = (ε+1)log₂(ε+1) − ε log₂ ε`. Here `|B|` is the
dimension of the channel output and `Bres` is Bob's share of the resource state `ω`. -/
theorem theorem_20 {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
    [Nonempty B]
    {R Bres : Type} [Fintype R] [DecidableEq R] [Fintype Bres] [DecidableEq Bres]
    (N : WildeQIT.QChannel A B) (ω : Matrix (R × Bres) (R × Bres) ℂ) (ε : ℝ)
    (h : IsApproxTeleSimulable N ω ε) :
    skaCapacity N ≤
      relEntEnt.val ω + ((2 * ε * Real.logb 2 (Fintype.card B) + gFun ε : ℝ) : EReal) := by sorry

end AmortizedEnt
