-- Prove2me | Theorems.hex_4b.hex_78.Thm_TCS500_Atlas_TCS6593
-- name    : TCS500.Atlas.TCS6593
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:26.461941+00:00
-- url     : https://prove2.me/theorems/4b78b0cb-e216-5957-82ad-aa2eafe0728c
-- title:
--   Exponential Time Hypothesis (TCS-6593)
-- statement:
--   Is $s_3>0$ in the deterministic bit model defined below? Equivalently, does there exist one real $c>0$ such that no 3-SAT decider A has a runtime bound $t_A(F)\le C\,2^{c n(F)}(N(F)+1)^d$ on every valid 3-CNF formula F for any fixed integers $C\ge1,d\ge0$? The same positive c must exclude all such algorithms. This is the deterministic Exponential Time Hypothesis.
--
--   Use the shared [bounded-width CNF encoding and rate $s_q$](https://vaclavrozhon.github.io/atlas/definitions.html#sat-encoding). The exponential term uses the number of distinct variables $n(F)$. The polynomial factor uses the full input length $N(F)$, including every repeated clause. The decider may depend on the fixed width $q$.
--
--   This card specializes q to 3. Its negation, $s_3=0$, means that for every real $\varepsilon>0$ there is a 3-SAT decider $A_\varepsilon$ with fixed constants $C_\varepsilon,d_\varepsilon$ satisfying $t_{A_\varepsilon}(F)\le C_\varepsilon 2^{\varepsilon n(F)}(N(F)+1)^{d_\varepsilon}$ on every valid formula. The machine and constants may depend on $\varepsilon$. This statement does not require one machine with a single subexponential runtime bound, nor a computable map from $\varepsilon$ to a machine.
--
--   Give a complete Lean-checked proof of $s_3>0$ or of $s_3=0$ for the explicitly defined rate. A positive answer requires a positive constant excluding every valid deterministic decider at that exponential rate, with any polynomial input factor. A negative answer must establish arbitrarily small attainable positive exponents with the stated quantifiers. A fixed improved positive exponent, a bound for a restricted algorithm class, or a conditional lower bound does not settle this question. No numerical estimate of $s_3$ is requested: the target is its strict positivity.
-- source:
--   TCS-6593, Exponential Time Hypothesis, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6593. Russell Impagliazzo; Ramamohan Paturi On the Complexity of k-SAT, JCSS 62(2), 367–375; online 21 January 2001; pp. 367–369 define the rates and Theorem 1 equates positive rate at width three with positive rates at fixed widths. DOI 10.1006/jcss.2000.1727. https://cseweb.ucsd.edu/~paturi/myPapers/pubs/ImpagliazzoPaturi_2001_jcss.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/SAT/BenchmarkSAT.lean (TCS500.SAT.RawETH).

import Definitions.hex_0c.hex_83.Def_TCS500_Atlas_BoundedWidthSAT
open TCS500.SAT

theorem TCS500.Atlas.TCS6593 :
    ∃ c : ℝ, 0 < c ∧ ¬ RawInTime 3 c := by sorry
