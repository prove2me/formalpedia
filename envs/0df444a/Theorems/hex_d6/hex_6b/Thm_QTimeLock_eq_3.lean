-- Prove2me | Theorems.hex_d6.hex_6b.Thm_QTimeLock_eq_3
-- name    : QTimeLock.eq_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:07.589739+00:00
-- url     : https://prove2.me/theorems/d66b9119-4ce7-5a56-a3bd-11884a707e25
-- title:
--   Eq. (3) — Grover rotation $(R_{\mathrm{Init}}R_s)^q|\mathrm{Init}\rangle$
-- statement:
--   On the space with orthonormal basis $\{|\bot\rangle,|1\rangle,\dots,|N\rangle\}$, let $0<\theta<\pi/2$ with $N\sin^2\theta\le1$. Let $|\mathrm{Init}\rangle=\sqrt{1-N\sin^2\theta}\,|\bot\rangle+\sin\theta\sum_{x\in[N]}|x\rangle$, let $s\in[N]$ be the marked element, $R_s=I-2|s\rangle\langle s|$, $R_{\mathrm{Init}}=2|\mathrm{Init}\rangle\langle\mathrm{Init}|-I$ and $|\mathrm{Bad}\rangle=(|\mathrm{Init}\rangle-\sin\theta|s\rangle)/\cos\theta$. Then for every integer $q\ge0$,
--   $$(R_{\mathrm{Init}}R_s)^q|\mathrm{Init}\rangle=\sin((2q+1)\theta)\,|s\rangle+\cos((2q+1)\theta)\,|\mathrm{Bad}\rangle .$$
--
--   Each iteration rotates by $2\theta$ in the plane spanned by $|s\rangle$ and $|\mathrm{Bad}\rangle$. With $(2g+1)\theta=\pi/2$ the state after $g$ iterations is $|s\rangle$; this is used in Lemma 2.7 and, with the solver's angle, in the correctness proof (Lemma 4.1, Claim 4.2).
--
--   Differences from the source:
--   - generalization: θ = π/(4g+2) with g = ⌈π/(4φ) − 1/2⌉, φ = arcsin(1/√N), N ≥ 2 → any θ ∈ (0, π/2) with N sin²θ ≤ 1, any N; reason: the derivation uses only that |Init⟩ is a unit vector with ⟨s|Init⟩ = sin θ and cos θ ≠ 0; the source's θ ≤ φ < π/2 satisfies both, and Lemma 4.1 applies the identity with the solver's θ = π/(4⌈T/2⌉ − 2)
-- source:
--   Ananth, Lin, Quantum Time-Lock Puzzles in the Quantum Random Oracle Model, arXiv:2609.38894v1, p. 11, proof of Lemma 2.7, Equation (3)

import Mathlib
import Definitions.hex_0d.hex_c8.Def_QTimeLock_Grover

set_option autoImplicit false

open scoped Matrix ComplexOrder

namespace QTimeLock

/-- **Equation (3)** (arXiv:2609.38894v1, proof of Lemma 2.7, p. 11). On the space with orthonormal
basis `{|⊥⟩, |1⟩, …, |N⟩}`, let `0 < θ < π/2` with `N sin²θ ≤ 1`, let
`|Init⟩ = √(1 − N sin²θ)|⊥⟩ + sin θ ∑_{x∈[N]}|x⟩`, `R_s = I − 2|s⟩⟨s|`, `R_Init = 2|Init⟩⟨Init| − I`
and `|Bad⟩ = (|Init⟩ − sin θ|s⟩)/cos θ`. Then for every integer `q ≥ 0`,
`(R_Init R_s)^q |Init⟩ = sin((2q + 1)θ)|s⟩ + cos((2q + 1)θ)|Bad⟩`. -/
theorem eq_3 (N : ℕ) (s : Fin N) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2)
    (hN : (N : ℝ) * Real.sin θ ^ 2 ≤ 1) (q : ℕ) :
    (reflAbout (initState (Fin N) θ) * markRefl (some s)) ^ q *ᵥ initState (Fin N) θ =
      (Real.sin ((2 * q + 1) * θ) : ℂ) • ket (some s) +
        (Real.cos ((2 * q + 1) * θ) : ℂ) • badVec (Fin N) θ s := by sorry

end QTimeLock
