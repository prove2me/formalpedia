-- Prove2me | Theorems.hex_b9.hex_46.Thm_OpenProblems_QEDE134_claim
-- name    : OpenProblems.QEDE134.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:49:56.756051+00:00
-- url     : https://prove2.me/theorems/b9462dad-1183-43eb-b220-b62ccf53ae95
-- title:
--   Turán density of the tight 5-cycle
-- statement:
--   For a 3-graph $H$ write $C_5^{(3)}\subseteq H$ if there are distinct $v_0,\dots,v_4\in V(H)$ with $\{v_i,v_{i+1},v_{i+2}\}\in E(H)$ for all $i\in\mathbb Z/5$. Let $\mathrm{ex}(n)=\max\{|E(H)|: |V(H)|=n,\ C_5^{(3)}\not\subseteq H\}$. Prove that $\pi(C_5^{(3)}):=\lim_{n\to\infty}\mathrm{ex}(n)/\binom n3 = 2\sqrt3-3$. (The limit exists by averaging; $\pi(C_5^{(3)})\ge 2\sqrt3-3$ is known.)
-- source:
--   QED open problem QED-E134, https://floration.github.io/QED/#QED-E134

import Mathlib
import Definitions.hex_52.hex_2e.Def_QED_E134

namespace OpenProblems.QEDE134
theorem claim : Claim := by sorry
end OpenProblems.QEDE134
