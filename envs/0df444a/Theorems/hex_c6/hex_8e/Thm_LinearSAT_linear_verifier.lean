-- Prove2me | Theorems.hex_c6.hex_8e.Thm_LinearSAT_linear_verifier
-- name    : LinearSAT.linear_verifier
-- status  : Proved
-- author  : @kaoru123XD
-- created : 2026-12-19T01:11:36.397801+00:00
-- url     : https://prove2.me/theorems/c68e80e0-da5a-5f12-afb0-439f7d8c4d72
-- title:
--   A deterministic linear verifier and an exact certificate characterization
-- statement:
--   For bit strings $x,y$ let $P(x,y)=1^{|x|}0xy$. Let $Y(f,v)$ list $v(i)$ once per occurrence of $X_i$ in left-to-right order. The language $\mathrm{Check}$ contains exactly the strings $P(E(f),Y(f,v))$ with $f(v)=1$. The two claims are
--
--   $$
--   \begin{aligned}
--   &\mathrm{Check}\in\mathrm{DTIME}(n),\\
--   &\forall x,\quad x\in\mathrm{SAT}\iff
--   \exists y,\ |y|\le |x|\ \land\ P(x,y)\in\mathrm{Check}.
--   \end{aligned}
--   $$
--
--   For the verifier, $n$ is the entire paired input length, including the length prefix. Every occurrence of one variable must carry the same value. A formula with no variables uses an empty witness. All malformed pairs must be rejected.
--
--   This gives a precise boundary between checking an assignment and deciding SAT with only the original input.
-- source:
--   Research target 3. The certificate is mission-specific. Compare the polynomial checking relation on p. 5 of S. Cook, The P versus NP Problem, Clay Mathematics Institute, pp. 4–5, Definitions 3–4, Proposition 1(c) and the Satisfiability paragraphs. https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf#page=4 TCS500 Atlas, Group A, Computation.lean, AtlasA.pack, pair, codeNat, Class, P, NP, FP, Reduction and CompleteNP. https://prove2.me/theorems/59d04fc9-8a36-5937-a660-4117fc7edd1d

import Definitions.hex_80.hex_38.Def_LinearSAT_Search

open AtlasA LinearSAT

theorem LinearSAT.linear_verifier :
    Check ∈ DTIME (fun n => n) ∧
    ∀ x : Bits, SAT x ↔ ∃ y : Bits, y.length ≤ x.length ∧ Check (pair x y) := by sorry
