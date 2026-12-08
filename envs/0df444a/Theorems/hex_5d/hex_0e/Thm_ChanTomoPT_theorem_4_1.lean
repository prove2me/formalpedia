-- Prove2me | Theorems.hex_5d.hex_0e.Thm_ChanTomoPT_theorem_4_1
-- name    : ChanTomoPT.theorem_4_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:49:51.343666+00:00
-- url     : https://prove2.me/theorems/5d0e93b5-507b-573c-88e9-f3de85f9e5ac
-- title:
--   Theorem 4.1 — discriminating ≥ exp(Cd²) Type I isometries needs min{C^{3/2}/21, 1/(√2e⁵)}·d²/ε queries
-- statement:
--   Let $C>0$ and $d\ge8/C$. Let $N\subseteq\{V_{\varepsilon,U}\mid U\in\mathbb U_{2\lfloor d/2\rfloor}\}$ (Eq. (28)) with $|N|\ge\exp(Cd^2)$. Any algorithm distinguishing the isometries in $N$ with success probability at least $2/3$ uses at least $\min\{C^{3/2}/21,1/(\sqrt2e^5)\}\cdot d^2/\varepsilon$ queries.
--
--   Differences from the source:
--   - reading: Section 4.1.1 standing assumptions → D ≥ d ≥ 2, ε ∈ (0, 1/2) as hypotheses; reason: trap 19: section assumptions are binders
--   - encoding: tester {T_V}_{V∈N} labelled by N → sequential tester with arbitrary outcome type and a guess map g; reason: labelled testers are the case ι = N, g = id; merging outcomes shows the two are equivalent
--   - reading: Let C > 0 be a constant → C a universally quantified positive real; reason: the statement holds for each C
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Theorem 4.1, p. 28

import Mathlib
import Definitions.hex_4d.hex_59.Def_ChanTomoPT_Tester
import Definitions.hex_d0.hex_79.Def_ChanTomoPT_TypeI

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Theorem 4.1** (arXiv:2604.17369v2, Theorem 4.1, p. 28). Let `C > 0` and `d ≥ 8/C`. Let
`N ⊆ {V_{ε,U} | U ∈ U_{2⌊d/2⌋}}` (Eq. (28)) with `|N| ≥ exp(C d²)`. Then any algorithm that
distinguishes the isometries in `N` with success probability at least `2/3` uses at least
`min{C^{3/2}/21, 1/(√2 e⁵)} · d²/ε` queries.

The Type I standing assumptions (§4.1.1, p. 27) are hypotheses: `D ≥ d ≥ 2`, `ε ∈ (0, 1/2)`. The
algorithm is any sequential tester (Definition 2.11: adaptive, coherent) with an arbitrary outcome
type and a guess `g`; success is averaged over a uniform `V ∈ N` (Problem 2.12). -/
theorem theorem_4_1 (C : ℝ) (hC : 0 < C) (d D : ℕ) (hd : 2 ≤ d) (hdC : 8 / C ≤ d) (hdD : d ≤ D)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (N : Finset (Matrix (Fin D) (Fin d) ℂ))
    (hN : ∀ V ∈ N, ∃ U ∈ Matrix.unitaryGroup (Fin (dPrime d)) ℂ, V = VI d D ε U)
    (hcard : Real.exp (C * d ^ 2) ≤ N.card) (n : ℕ) {ι : Type}
    (T : SeqTester (Fin d) (Fin D) n ι) (g : ι → Matrix (Fin D) (Fin d) ℂ)
    (hsucc : (2 / 3 : ℝ) ≤ discrimSuccess T.T N g) :
    min (C ^ (3 / 2 : ℝ) / 21) (1 / (Real.sqrt 2 * Real.exp 5)) * d ^ 2 / ε ≤ n := by sorry

end ChanTomoPT
