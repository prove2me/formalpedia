-- Prove2me | Theorems.hex_a7.hex_d5.Thm_AmortizedEnt_theorem_21
-- name    : AmortizedEnt.theorem_21
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:13:05.971156+00:00
-- url     : https://prove2.me/theorems/a7d5aef5-d8c7-507b-871a-13df421f3b1c
-- title:
--   Theorem 21 — $Q_{PPT,\leftrightarrow}(\mathcal N)\le R(R;B)_\omega+2\varepsilon\log_2|B|+g(\varepsilon)$ for $(\varepsilon,\omega_{RB})$-approximately PPT-simulable channels
-- statement:
--   If a channel $\mathcal N_{A\to B}$ is $(\varepsilon,\omega_{RB})$-approximately PPT-simulable — some channel $\mathcal M_{A\to B}$ that is exactly $\omega$-PPT-simulable has $\frac12\|\mathcal N-\mathcal M\|_\diamond\le\varepsilon$ — then its PPT-assisted quantum capacity satisfies
--   $$Q_{PPT,\leftrightarrow}(\mathcal N_{A\to B})\le R(R;B)_\omega+2\varepsilon\log_2|B|+g(\varepsilon),$$
--   $R$ the Rains relative entropy and $|B|$ the channel output dimension. No range is imposed on $\varepsilon$.
--
--   Differences from the source:
--   - encoding: finite-dimensional systems of nonzero dimension; quantum channels (CPTP maps) → finite nonempty index types; channels as finite normalized Kraus families (published WildeQIT.QChannel); reason: the same objects in finite dimension; Nonempty only excludes zero-dimensional spaces, which the paper never uses
--   - reading: ω_{RB} with Bob's share written B, and |B| the channel output dimension → Bob's share is a separate finite type Bres; |B| = card B of the channel output; reason: the paper writes B for both systems; Theorem 12 fixes |B| as the channel output dimension
--   - reading: an "(n, 2^{n(R−δ)}, ε) protocol" → an (n, K, ε) protocol with natural K ≥ 2^{n(R−δ)}; reason: 2^{n(R−δ)} is in general not an integer; this reading gives the largest capacity, so the upper bound keeps full strength
--   - reading: "T_{B'} ∘ N_{AB→A'B'} ∘ T_B" in the definition of a PPT channel P (p. 18) → T_{B'} ∘ P ∘ T_B CPTP, with P itself a channel; reason: the sentence defines P; the letter N is a notation slip
--   - encoding: values in [0, +∞] (entanglement quantities, capacities) → EReal; reason: Lean convention; the same values
-- source:
--   E. Kaur, M. M. Wilde, Amortized entanglement of a quantum channel and approximately teleportation-simulable channels, arXiv:1707.07721v3, Theorem 21, p. 21 (PDF p. 21)

import Mathlib
import Definitions.hex_3c.hex_bf.Def_AmortizedEnt_EntMeasure
import Definitions.hex_37.hex_b4.Def_AmortizedEnt_Simulation
import Definitions.hex_f0.hex_71.Def_AmortizedEnt_Protocols

open Matrix
open scoped Kronecker ComplexOrder

namespace AmortizedEnt

/-- **Theorem 21** (arXiv:1707.07721v3, p. 21, Eq. (5.3)). If a channel `N_{A→B}` is
`(ε, ω_{RB})`-approximately PPT-simulable, then its PPT-assisted quantum capacity obeys
`Q_{PPT,↔}(N) ≤ R(R;B)_ω + 2ε log₂|B| + g(ε)`. -/
theorem theorem_21 {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
    [Nonempty B]
    {R Bres : Type} [Fintype R] [DecidableEq R] [Fintype Bres] [DecidableEq Bres]
    (N : WildeQIT.QChannel A B) (ω : Matrix (R × Bres) (R × Bres) ℂ) (ε : ℝ)
    (h : IsApproxPPTSimulable N ω ε) :
    pptCapacity N ≤
      rains.val ω + ((2 * ε * Real.logb 2 (Fintype.card B) + gFun ε : ℝ) : EReal) := by sorry

end AmortizedEnt
