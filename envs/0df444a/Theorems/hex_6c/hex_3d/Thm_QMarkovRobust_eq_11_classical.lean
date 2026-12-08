-- Prove2me | Theorems.hex_6c.hex_3d.Thm_QMarkovRobust_eq_11_classical
-- name    : QMarkovRobust.eq_11_classical
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:29.743329+00:00
-- url     : https://prove2.me/theorems/6c3d0e5f-b0e4-52ce-85a4-29eff018eb13
-- title:
--   Eq. (11), classical case (corrected: minimiser $P_YP_{X|Y}P_{Z|Y}$) — $I(X:Z|Y)=\min\{D(P\|Q):Q\text{ Markov}\}$
-- statement:
--   For every joint distribution $P_{XYZ}$ of three random variables on finite alphabets:
--
--   1. $Q^\star=P_YP_{X|Y}P_{Z|Y}$ is a distribution and a Markov chain $X\to Y\to Z$;
--   2. $D(P\|Q^\star)=I(X:Z|Y)$;
--   3. $I(X:Z|Y)\le D(P\|Q)$ for every Markov chain $Q$.
--
--   Together these say $I(X:Z|Y)=\min\{D(P\|Q):Q\text{ Markov}\}$, attained at $Q^\star$ (Eqs. (11)-(12)). Moreover $I(X:Z|Y)=0$ if and only if $P$ is a Markov chain (Eqs. (9)-(10)). All quantities are in bits, and $D$ is $+\infty$ without absolute continuity.
--
--   Differences from the source:
--   - correction: Eq. (12): minimiser Q(xyz) = P_Y(y) P_X|Y(x|y) P_Z|X(z|x) → markovProj P = P_XY P_YZ / P_Y, i.e. P_Y P_X|Y P_Z|Y; reason: the proof (13)-(18) sets Q_Y = P_Y, Q_Z|Y = P_Z|Y, Q_X|Y = P_X|Y; the printed P_Y P_X|Y P_Z|X is not Markov X → Y → Z in general (e.g. X = Z uniform bit, Y constant: it is P, with I = 1 > 0)
--   - encoding: Markov chain Q = Q_Y Q_X|Y Q_Z|Y (Eqs. (7), (13)) → ∀ x y z, Q(x,y,z) Q_Y(y) = Q_XY(x,y) Q_YZ(y,z); reason: equivalent for distributions; no conditional is needed where Q_Y(y) = 0
--   - encoding: P_Y P_X|Y P_Z|Y with conditionals undefined where P_Y(y) = 0 → markovProj P = 0 on {P_Y(y) = 0}; reason: these points carry no mass under P or Q⋆
--   - reading: I(X:Z|Y) = min{D(P‖Q) : Q Markov} → Q⋆ is a Markov distribution with D(P‖Q⋆) = I, and I ≤ D(P‖Q) for every Markov distribution Q; reason: this is attainment plus the lower bound, i.e. the minimum
--   - reading: the I = 0 ⇔ Markov characterization (9)-(10), stated before (11) on p. 3 → conjunct classicalCMI P = 0 ↔ IsMarkovChain P; reason: planned as part of this item by the brief (Section II's result)
--   - encoding: D(P‖Q) in bits, +∞ off absolute continuity → klDiv2 P Q : EReal; reason: EReal represents +∞
-- source:
--   B. Ibinson, N. Linden, A. Winter, Robustness of quantum Markov chains, arXiv:quant-ph/0611057v1, Eq. (11), classical case, p. 3

import Mathlib
import Definitions.hex_40.hex_4b.Def_QMarkovRobust_Classical

namespace QMarkovRobust

/-- Ibinson, Linden, Winter, arXiv:quant-ph/0611057v1, Eq. (11), classical case (PDF p. 3), with
Eq. (12) corrected and Eqs. (9)-(10). For every joint distribution `P` of `X, Y, Z` on finite
alphabets: the Markov chain `Q⋆ = P_Y P_{X|Y} P_{Z|Y}` is a distribution and a Markov chain
`X → Y → Z`, `D(P‖Q⋆) = I(X:Z|Y)`, every Markov chain `Q` has `I(X:Z|Y) ≤ D(P‖Q)` (so
`I(X:Z|Y) = min {D(P‖Q) : Q Markov}`), and `I(X:Z|Y) = 0` iff `P` is a Markov chain. All
quantities in bits; `D` is `+∞` without absolute continuity. -/
theorem eq_11_classical {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (P : X × Y × Z → ℝ) (hP : IsDist P) :
    IsDist (markovProj P) ∧ IsMarkovChain (markovProj P) ∧
      klDiv2 P (markovProj P) = ((classicalCMI P : ℝ) : EReal) ∧
      (∀ Q : X × Y × Z → ℝ, IsDist Q → IsMarkovChain Q →
        ((classicalCMI P : ℝ) : EReal) ≤ klDiv2 P Q) ∧
      (classicalCMI P = 0 ↔ IsMarkovChain P) := by sorry

end QMarkovRobust
