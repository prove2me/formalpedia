-- Prove2me | Theorems.hex_51.hex_72.Thm_ChanTomoPT_theorem_4_4
-- name    : ChanTomoPT.theorem_4_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:51:29.361265+00:00
-- url     : https://prove2.me/theorems/51721a1e-cfe6-5b0a-a5b1-ae22a9a44b8f
-- title:
--   Theorem 4.4 — discriminating ≥ exp(C(D−d)min{d,D−d}) Type II isometries needs min{C²/32, 1/(2e⁴)}·(D−d)min{d,D−d}/ε² queries
-- statement:
--   Let $C>0$ and $D-d\ge64/C^2$. Let $N\subseteq\{V_{\varepsilon,U}\mid U\in\mathbb U_{D-d}\}$ (Eq. (40)) with $|N|\ge\exp(C(D-d)\min\{d,D-d\})$. Any algorithm distinguishing the isometries in $N$ with success probability at least $2/3$ uses at least $\min\{C^2/32,1/(2e^4)\}(D-d)\min\{d,D-d\}/\varepsilon^2$ queries.
--
--   Differences from the source:
--   - reading: Section 4.2.1 standing assumptions → D > d, ε ∈ (0, 1/2), positive integer d′ ≤ min{d, D − d} as hypotheses; reason: trap 19: section assumptions are binders
--   - encoding: tester {T_V}_{V∈N} labelled by N → sequential tester with arbitrary outcome type and a guess map g; reason: labelled testers are the case ι = N, g = id
--   - reading: Let C > 0 be a constant → C a universally quantified positive real; reason: the statement holds for each C
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Theorem 4.4, p. 32

import Mathlib
import Definitions.hex_4d.hex_59.Def_ChanTomoPT_Tester
import Definitions.hex_e7.hex_43.Def_ChanTomoPT_TypeII

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Theorem 4.4** (arXiv:2604.17369v2, Theorem 4.4, p. 32). Let `C > 0` and `D − d ≥ 64/C²`. Let
`N ⊆ {V_{ε,U} | U ∈ U_{D−d}}` (Eq. (40)) with `|N| ≥ exp(C (D − d) min{d, D − d})`. Then any
algorithm that distinguishes the isometries in `N` with success probability at least `2/3` uses at
least `min{C²/32, 1/(2e⁴)} · (D − d) min{d, D − d} / ε²` queries.

The Type II standing assumptions (§4.2.1, p. 32) are hypotheses: `D > d`, `ε ∈ (0, 1/2)`, a
positive integer `d′ ≤ min{d, D − d}`. The algorithm is any sequential tester (Definition 2.11)
with an arbitrary outcome type and a guess `g`; success is averaged over a uniform `V ∈ N`. -/
theorem theorem_4_4 (C : ℝ) (hC : 0 < C) (d D d' : ℕ) (hdD : d < D) (hd'0 : 0 < d') (hd'1 : d' ≤ d)
    (hd'2 : d' ≤ D - d) (hDC : 64 / C ^ 2 ≤ (D : ℝ) - d) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (N : Finset (Matrix (Fin D) (Fin d) ℂ))
    (hN : ∀ V ∈ N, ∃ U ∈ Matrix.unitaryGroup (Fin (D - d)) ℂ, V = VII d D d' ε U)
    (hcard : Real.exp (C * ((D : ℝ) - d) * (min d (D - d) : ℕ)) ≤ N.card) (n : ℕ) {ι : Type}
    (T : SeqTester (Fin d) (Fin D) n ι) (g : ι → Matrix (Fin D) (Fin d) ℂ)
    (hsucc : (2 / 3 : ℝ) ≤ discrimSuccess T.T N g) :
    min (C ^ 2 / 32) (1 / (2 * Real.exp 4)) * (((D : ℝ) - d) * (min d (D - d) : ℕ)) / ε ^ 2 ≤ n := by sorry

end ChanTomoPT
