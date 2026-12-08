-- Prove2me | Theorems.hex_c2.hex_33.Thm_LeungSmithContinuity_example_5B
-- name    : LeungSmithContinuity.example_5B
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:13.299176+00:00
-- url     : https://prove2.me/theorems/c233f24d-8edd-5f59-9124-90c4debf52bd
-- title:
--   Example (Sec. V.B): $Q(\mathcal N)=0$, $Q(\mathcal M_n)\ge1$ and $\|\mathcal N-\mathcal M_n\|_\diamond\le2/\log n$ for the 50% erasure channel
-- statement:
--   With $H$, $H_+$, $\mathrm{id}_n$ and $\log$ as in Sec. V.A, let $\mathcal N:T(H_+)\to T(H)$ be the 50% erasure channel $\mathcal N(\rho)=\frac12\mathrm{Tr}(\rho)|0\rangle\langle0|+\frac12\rho$ (46) and $\mathcal M_n=(1-\frac1{\log n})\mathcal N+\frac1{\log n}\mathrm{id}_n$ (47). Then $\mathcal N$ is a channel and $Q(\mathcal N)=0$; and for every $n\ge2$, $\mathrm{id}_n$ and $\mathcal M_n$ are channels,
--   $$Q(\mathcal M_n)\ge1,\qquad\|\mathcal N-\mathcal M_n\|_\diamond\le\tfrac2{\log n},$$
--   where $Q$ is the operational quantum capacity (Definition 5) of channels on trace-class operators. So $Q$ is not continuous for channels with infinite-dimensional output.
--
--   Differences from the source:
--   - reading: $\mathcal M_n=(1-\frac1{\log n})\mathcal N+\frac1{\log n}\mathrm{id}_n$, range of $n$ not stated → every $n\ge2$; reason: $\frac1{\log n}$ is undefined at $n=1$ ($\log1=0$), and for $n\ge2$ it lies in $(0,1]$ so $\mathcal M_n$ is a convex combination of channels
--   - reading: "Consider the channels $\mathcal N$ and $\mathcal M_n$" → conclusions that $\mathcal N$, $\mathrm{id}_n$ and $\mathcal M_n$ are channels; reason: the source asserts that these maps are channels; the Lean statement makes that claim explicit instead of assuming it
--   - reading: "N is a 50% erasure channel, so that $Q(\mathcal N)=0$" → $Q(\mathcal N)=0$ as a conclusion; reason: it is part of the printed claim, stated as a consequence, not an assumption
--   - encoding: $\mathcal N(\rho)=\frac12\mathrm{Tr}(\rho)|0\rangle\langle0|+\frac12\rho$ and $\mathrm{id}_n$ on matrix units → the same formulas on all trace-class operators ($\rho$ viewed in $T(H)$ through $H_+\subseteq H$), $\mathrm{id}_n(X)=P_nXP_n+\mathrm{Tr}((1-P_n)X)|0\rangle\langle0|$; reason: the unique linear trace-norm-continuous extensions
--   - encoding: channels $T(H_+)\to T(H)$ on trace-class operators; diamond norm of Eq. (2); capacities of Definitions 3 and 5 → maps on matrices indexed by $\{i\ge1\}$ and $\mathbb N$ that are channels on trace-class matrices (trace norm = supremum over finite compressions); diamond norm in $[0,\infty]$ over finite references and states; capacities in $[-\infty,\infty]$ (`EReal`); reason: same objects: trace norms and the diamond norm are limits over finite compressions and finite references, and `EReal` avoids a junk value for an infinite capacity
-- source:
--   Leung, Smith, Continuity of quantum channel capacities, arXiv:0810.4931v2, Example (Sec. V.B, p. 8), p. 8

import Mathlib
import Definitions.hex_d3.hex_e4.Def_LeungSmithContinuity_InfDim
import Definitions.hex_78.hex_7b.Def_LeungSmithContinuity_InfExamples

namespace LeungSmithContinuity

open InfDim

/-- **Example (Sec. V.B, p. 8)**. The 50% erasure channel `N(ρ) = ½ Tr(ρ)|0⟩⟨0| + ½ρ` (46),
`T(H₊) → T(H)`, has `Q(N) = 0`; with `M_n = (1 − 1/log n) N + (1/log n) id_n` (47), for every
`n ≥ 2` the maps `id_n`, `M_n` are channels, `Q(M_n) ≥ 1` (48) and `‖N − M_n‖_⋄ ≤ 2/log n`.

Formalization note: `Q` is the operational quantum capacity of Definition 5 for channels on
trace-class operators, valued in `EReal`; `log` is base 2; `n ≥ 2`. -/
theorem example_5B :
    IsChannel exB_N ∧ quantumCapacity exB_N = 0 ∧
    ∀ n : ℕ, 2 ≤ n →
      IsChannel (idn n) ∧ IsChannel (exB_M n) ∧ 1 ≤ quantumCapacity (exB_M n) ∧
      dnorm exB_N (exB_M n) ≤ ENNReal.ofReal (2 / Real.logb 2 n) := by sorry

end LeungSmithContinuity
