-- Prove2me | Theorems.hex_ad.hex_3d.Thm_TCS500_Atlas_TCS4754
-- name    : TCS500.Atlas.TCS4754
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:56:09.372486+00:00
-- url     : https://prove2.me/theorems/ad3db01b-4769-536b-8b9c-c5a2f0abb011
-- title:
--   Unconditional zero knowledge for gap circuit complexity (TCS-4754)
-- statement:
--   Is there a fixed rational $\varepsilon\in(0,1/2)$ for which $\mathrm{Gap}_{\varepsilon}\mathrm{MCSP}$ admits a computational zero-knowledge interactive proof system without a computational hardness assumption? Given the length-$N=2^n$ truth table of a Boolean function, the promise distinguishes circuit size at most $N^\varepsilon$ from size greater than $N^{1-\varepsilon}$. This card selects the MCSP branch of the original question and the gap family used by Hirahara and Nanashima; it does not claim equivalence with every MINKT or other gap variant.
--
--   The common input is the full truth table $x$ of a function $f:\{0,1\}^n\to\{0,1\}$, with $n\geq1$ and $N=2^n$. Let $\operatorname{CC}_{\mathrm{DM}}(f)$ be its minimum Boolean circuit size. Fix the standard basis of binary AND and OR and unary NOT, with constant inputs available, arbitrary fan-out, one output, and size equal to the number of gates. Circuits are acyclic and compute every truth-table entry correctly.
--
--   A yes-instance satisfies $\operatorname{CC}_{\mathrm{DM}}(f)\leq N^\varepsilon$. A no-instance satisfies $\operatorname{CC}_{\mathrm{DM}}(f)>N^{1-\varepsilon}$. Inputs between these thresholds have no required decision outcome. The strict no-threshold follows the formal definition in the later source; the thresholds need not be integers. The constant $\varepsilon$ is chosen once, not supplied per instance. The task has both low-complexity and high-complexity promised inputs at arbitrarily large lengths.
--
--   An interactive proof has an honest prover $P$ and a randomized verifier $V$. Total communication, rounds and verifier computation are polynomial in $N$, the explicit truth-table length. No computational bound is imposed on the prover. On every yes-instance, the honest interaction accepts with probability at least $2/3$. On every no-instance, every cheating prover, including an unbounded one, causes acceptance with probability at most $1/3$. This is a proof system; soundness only against efficient provers would be an argument system.
--
--   Computational zero knowledge requires that for every randomized polynomial-time verifier $V^*$, including one given arbitrary polynomial-length auxiliary information $z$, there is a randomized polynomial-time simulator $S_{V^*}$. Given only $x,z$, it produces a distribution computationally indistinguishable from the entire view of $V^*$ in the honest-prover interaction on $x$. That view includes the common input, auxiliary information, verifier randomness, messages and final output. The simulator is not given a small circuit or other witness.
--
--   Indistinguishability is required on all yes-instances: every polynomial-size distinguishing circuit has only negligible advantage in $N$, uniformly over these instances and polynomial-length auxiliary strings. Use the [negligible-function convention](https://vaclavrozhon.github.io/atlas/definitions.html#crypto) in $N$. The simulator and verifier use the ordinary polynomial-time convention of the later source. No setup, random oracle, trusted third party or hardness assumption is supplied.
--
--   The chosen circuit basis fixes a concrete representation. The existential constant-gap formulation tolerates constant-factor changes of standard finite bases by choosing a slightly wider gap and handling finitely many small lengths separately. It does not identify circuits with a shortest program: MINKT instead bounds the program length needed to print a string within a supplied time budget, and its gap parameters constitute a separate choice.
--
--   The target asks for one protocol meeting worst-case completeness, soundness and zero knowledge at every input length. A protocol that succeeds on most inputs from a particular distribution or only at infinitely many lengths is a weaker result.
--
--   Give some fixed admissible gap constant and a protocol with proofs of polynomial verifier and simulator cost, completeness, soundness against all provers, and computational zero knowledge against arbitrary efficient auxiliary-input verifiers, without assuming one-way functions or another hardness premise. A negative answer must rule out the specified protocols for every constant in this selected gap family. Failure for that family would not by itself refute all alternatives in the original broader question.
-- source:
--   TCS-4754, Unconditional zero knowledge for gap circuit complexity, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-4754. Ren, Hanlin; Santhanam, Rahul A Relativization Perspective on Meta-Complexity, Section 1.1.3, Question 12: unconditional computational zero knowledge for some gap MCSP or MINKT; Section 2.3: relativization limitation. https://doi.org/10.4230/LIPIcs.STACS.2022.54. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/ExtendedZeroKnowledge.lean (Atlas500.B.Extended.zkGapMCSP).

import Definitions.hex_db.hex_52.Def_TCS500_B_Interactive

theorem TCS500.Atlas.TCS4754 :
    Atlas500.B.Extended.zkGapMCSP := by sorry
