-- Prove2me | Theorems.hex_4c.hex_a9.Thm_WernerTwoCopy_corollary_6_7
-- name    : WernerTwoCopy.corollary_6_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:37.59407+00:00
-- url     : https://prove2.me/theorems/4ca933cd-d282-5da9-9261-33fd8a4a3fd4
-- title:
--   Corollary 6.7 — crossed polarization $\langle\Phi(uv^*),\Phi(st^*)\rangle=\langle\Phi(tv^*),\Phi(su^*)\rangle$
-- statement:
--   For $u,v,s,t\in\mathbb C^{d_1}\otimes\mathbb C^{d_2}$,
--
--   $$
--   \langle\Phi(uv^*),\Phi(st^*)\rangle=\langle\Phi(tv^*),\Phi(su^*)\rangle ,
--   $$
--
--   where $\langle\Phi(A),\Phi(B)\rangle=\langle\mathrm{tr}_1A,\mathrm{tr}_1B\rangle_F+\langle\mathrm{tr}_2A,\mathrm{tr}_2B\rangle_F$. In the proof of Theorem A it rewrites each cross term so that Cauchy–Schwarz and Lemma 6.4 apply.
--
--   Differences from the source:
--   - encoding: $d_1,d_2$ positive integers (Sections 5.1, 5.5) → $d_1,d_2\in\mathbb N$, $0$ included; reason: every vector and matrix space is zero, so the statement holds trivially there; the positive dimensions of Section 5.1 are a special case
-- source:
--   Fraser, Huber, Pozsgay, Vona, On the two-copy distillability of Werner states and a new partial trace inequality, arXiv:2607.24309v1, Corollary 6.7, Eq. (39), p. 8

import Mathlib
import Definitions.hex_d3.hex_40.Def_WernerTwoCopy_Inner
import Definitions.hex_aa.hex_4b.Def_WernerTwoCopy_Phi

open Matrix
open scoped ComplexOrder

namespace WernerTwoCopy

/-- **Corollary 6.7** (crossed polarization), arXiv:2607.24309v1, p. 8, Eq. (39). For
`u, v, s, t ∈ ℂ^{d1} ⊗ ℂ^{d2}`: `⟨Φ(uv*), Φ(st*)⟩ = ⟨Φ(tv*), Φ(su*)⟩`. -/
theorem corollary_6_7 (d1 d2 : ℕ) (u v s t : Fin d1 × Fin d2 → ℂ) :
    phiInner (outer u v) (outer s t) = phiInner (outer t v) (outer s u) := by sorry

end WernerTwoCopy
