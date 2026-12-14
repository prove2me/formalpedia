-- Prove2me | Theorems.hex_aa.hex_47.Thm_WeldedTreeHard_observation_2_5
-- name    : WeldedTreeHard.observation_2_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:28.168628+00:00
-- url     : https://prove2.me/theorems/aa47cdf6-c41e-5ab8-b44c-88ea55a6d424
-- title:
--   Observation 2.5 — pC_x|I[x→y]⟩ = |I[x→y]⟩ − m^{−1/2}|+_{x,I}⟩ + m^{−1/2}|I⟩, m = N − |I|
-- statement:
--   For an injective database $I$ over $[N]$, $x\notin\mathrm{Dom}(I)$, $y\in[N]\setminus\mathrm{Im}(I)$ and $m=N-|I|$: $pC_x|I[x\to y]\rangle=|I[x\to y]\rangle-\tfrac1{\sqrt m}|+_{x,I}\rangle+\tfrac1{\sqrt m}|I\rangle$.
--
--   Differences from the source:
--   - encoding: [N] → Fin N (0-based), the published InjDb N; reason: a relabeling
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Observation 2.5, p. 8

import Mathlib
import Definitions.hex_66.hex_ea.Def_WeldedTreeHard_Basic

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Observation 2.5** (Miloschewsky–Podder, arXiv:2609.20651v1, Observation 2.5, p. 8). Let `I ∈ I_N`,
`x ∉ Dom(I)`, and `y ∈ [N] \ Im(I)`, and let `m = N − |I|`. Then
`pC_x |I[x → y]⟩_I = |I[x → y]⟩ − (1/√m) |+_{x,I}⟩ + (1/√m) |I⟩`.

**Formalization Note.** `I_N`, `I[x → y]`, `|+_{x,I}⟩` and `pC_x` are the published `InjDb N`, `addPair`,
`plusState` and `pC` (the definitions of p. 7; `[N]` is `Fin N`). -/
theorem observation_2_5 (N : ℕ) (I : InjDb N) (x y : Fin N) (hx : I x = none)
    (hy : I.symm y = none) :
    pC N x (WeldedPath.ket (I.addPair x y)) =
      WeldedPath.ket (I.addPair x y) - ((Real.sqrt ((N - I.size : ℕ) : ℝ))⁻¹ : ℂ) • plusState I x +
        ((Real.sqrt ((N - I.size : ℕ) : ℝ))⁻¹ : ℂ) • WeldedPath.ket I := by sorry

end WeldedTreeHard
