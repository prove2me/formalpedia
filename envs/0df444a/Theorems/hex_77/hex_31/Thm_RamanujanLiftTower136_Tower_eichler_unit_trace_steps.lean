-- Prove2me | Theorems.hex_77.hex_31.Thm_RamanujanLiftTower136_Tower_eichler_unit_trace_steps
-- name    : RamanujanLiftTower136.Tower.eichler_unit_trace_steps
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:47:27.85562+00:00
-- url     : https://prove2.me/theorems/7731d0bf-65e7-529f-be1a-630455e97b40
-- title:
--   Prop 3.3: $|\tau_\pm(t)|<2\Rightarrow t\in\{-1,0,1\}$ and level-$4$ units have trace $\equiv 2 \pmod 4$
-- statement:
--   This formalizes the two trace computations in the proof of Proposition 3.3 that every unit of an Eichler order of level $Q^m$, $m\ge2$, is central.
--
--   **Setting.** A unit $x$ of reduced norm $1$ that is noncentral has, at each real embedding, reduced trace strictly between $-2$ and $2$. Write $\tau_\pm$ for the real embeddings of $F=\mathbb Q(\sqrt{17})$.
--
--   **Statement.**
--
--   1. **Archimedean step.** If $t\in\mathcal O_F$ satisfies $|\tau_+(t)|<2$ and $|\tau_-(t)|<2$, then $t\in\{-1,0,1\}$. Writing $t=(a+b\sqrt{17})/2$, the difference $\tau_+(t)-\tau_-(t)=b\sqrt{17}$ has absolute value less than $4$, which forces $b=0$.
--
--   2. **Dyadic step.** Modulo $4$, a determinant-one matrix $\begin{pmatrix}a&b\\0&e\end{pmatrix}$ over $\mathbb Z/4\mathbb Z$ has trace $2$:
--   $$ae=1\implies a+e\equiv2\pmod4 .$$
--   This is the reduction modulo $4$ of a determinant-one unit of the standard local Eichler order of level $2^m$, $m\ge2$.
--
--   3. **Contradiction.** No $t\in\{-1,0,1\}$ is congruent to $2$ modulo $4$.
--
--   Together, a noncentral unit of norm $1$ would have $\mathrm{trd}(x)\in\{-1,0,1\}$ by part 1 and $\mathrm{trd}(x)\equiv2\pmod 4$ by part 2, which is impossible by part 3.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 3.6, proof of Proposition 3.3: 'If x is noncentral, then at each real embedding the norm-one quaternion has reduced trace strictly between −2 and 2. Write t = trd(x) = (a + br)/2 ∈ O_F ... The difference of the two real values of t is br, so |b|r < 4 and therefore b = 0. Hence t ∈ Z and t ∈ {−1, 0, 1}. On the other hand ... Modulo 4, a determinant-one unit in that order is upper triangular with odd diagonal entries whose product is 1. Its two diagonal entries therefore have sum 2 (mod 4). Thus trd(x) ≡ 2 (mod 4), contradicting t ∈ {−1, 0, 1}.'

import Definitions.hex_0d.hex_4f.Def_RamanujanLiftTower136_Tower_Arithmetic
import Mathlib.Data.ZMod.Basic

namespace RamanujanLiftTower136.Tower
theorem eichler_unit_trace_steps :
    (∀ t : OF, |tauPlus (t : F)| < 2 → |tauMinus (t : F)| < 2 → t = -1 ∨ t = 0 ∨ t = 1) ∧
    (∀ a b c e : ZMod 4, c = 0 → a * e - b * c = 1 → a + e = 2) ∧
    (∀ t : ℤ, (t = -1 ∨ t = 0 ∨ t = 1) → (t : ZMod 4) ≠ 2) := by sorry
end RamanujanLiftTower136.Tower
