-- Prove2me | Theorems.hex_6e.hex_1a.Thm_QCapStrongConverse_lemma_7
-- name    : QCapStrongConverse.lemma_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:08:49.496616+00:00
-- url     : https://prove2.me/theorems/6e1a3dad-15cb-541d-bf02-abf356e02fc4
-- title:
--   Lemma 7 — the derivative of $-s\tilde H^\uparrow_{1/(1-s)}(R|B)_\omega$ is the entropy difference of the tilted state
-- statement:
--   Let $\omega_{RBE}$ be pure with $\omega_B>0$ and $\omega_E>0$ (the setting of Sec. III B and Lemma 6). The function
--   $$s\longmapsto-s\tilde H^\uparrow_{1/(1-s)}(R|B)_\omega\qquad(44)$$
--   extends to a continuously differentiable function on $[0,1)$ with value zero at $s=0$ and right derivative $H(B)_\omega-H(E)_\omega$ there. For every $0<s<1$,
--   $$\frac{d}{ds}\big[-s\tilde H^\uparrow_{1/(1-s)}(R|B)_\omega\big]=H(B)_\zeta-H(E)_\zeta,\qquad(45)$$
--   where $\zeta_{BE}$ is the tilted state (35) at parameter $s$.
--
--   Differences from the source:
--   - reading: Lemma 7 states no hypotheses on $\omega$ → the standing hypotheses of Sec. III B: $\omega_{RBE}$ pure, $\omega_B>0$, $\omega_E>0$; reason: Sec. III B opens with these assumptions and (45) refers to the tilted state of Lemma 6, which is defined under them (p. 9)
--   - encoding: 'extends to a continuously differentiable function on $[0,1)$ with value zero at $s=0$' → $f(0):=0$, `ContDiffOn ℝ 1 f (Set.Ico 0 1)` (one-sided at $0$), `HasDerivWithinAt f (H(B)_ω − H(E)_ω) (Set.Ici 0) 0`; reason: continuity of $f$ within $[0,1)$ at $0$ is the 'value zero' assertion
-- source:
--   Hao-Chung Cheng and Marco Tomamichel, No information transmission through quantum channels above capacity, arXiv:2609.08998v1, Lemma 7, p. 10, Eqs. (44)-(45)

import Mathlib
import Definitions.hex_19.hex_db.Def_QCapStrongConverse_Basic
import Definitions.hex_17.hex_f2.Def_QCapStrongConverse_Tilted

open Matrix Filter
open scoped ComplexOrder Kronecker Topology

namespace QCapStrongConverse

/-- **Lemma 7 (Derivative as an entropy difference).** arXiv:2609.08998v1, Lemma 7, p. 10,
Eqs. (44)–(45). In the setting of Lemma 6 (`ω_RBE` pure, `ω_B > 0`, `ω_E > 0`), the function
`f(s) = −s H̃↑_{1/(1−s)}(R|B)_ω` on `(0, 1)`, extended by `f(0) = 0`, is continuously
differentiable on `[0, 1)`, has right derivative `H(B)_ω − H(E)_ω` at `0`, and for every
`0 < s < 1` its derivative is `H(B)_ζ − H(E)_ζ`, `ζ = ζ_BE` the tilted state (35) at `s`. -/
theorem lemma_7 {R B E : Type*} [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E]
    (ω : Matrix (R × (B × E)) (R × (B × E)) ℂ) (hω : IsPure ω)
    (hωB : (ptraceRight (ptraceLeft ω)).PosDef) (hωE : (ptraceLeft (ptraceLeft ω)).PosDef) :
    let f : ℝ → ℝ := fun s => if s = 0 then 0 else -s * condRenyiUp (1 / (1 - s)) (ptraceThird ω)
    ContDiffOn ℝ 1 f (Set.Ico 0 1) ∧ f 0 = 0 ∧
    HasDerivWithinAt f
      (vnEntropy (ptraceRight (ptraceLeft ω)) - vnEntropy (ptraceLeft (ptraceLeft ω)))
      (Set.Ici 0) 0 ∧
    ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f
      (vnEntropy (ptraceRight (tiltedState (ptraceLeft ω) s)) -
        vnEntropy (ptraceLeft (tiltedState (ptraceLeft ω) s))) s := by sorry

end QCapStrongConverse
