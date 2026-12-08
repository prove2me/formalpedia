-- Prove2me | Theorems.hex_d5.hex_fe.Thm_TCS500_Atlas_TCS1138
-- name    : TCS500.Atlas.TCS1138
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:52:02.471484+00:00
-- url     : https://prove2.me/theorems/d5fee496-79f5-584c-afec-d1f359ce879a
-- title:
--   Polynomial-time computationally sound verification of \(\#\mathrm{SAT}\) (TCS-1138)
-- statement:
--   Do there exist deterministic uniform algorithms $P,V$, integers $C>c\ge1$, and a constant $K\ge2$ giving the following plain-model argument system for exact $\#\mathrm{SAT}$, without unproved hardness assumptions? On a Boolean formula $\Phi$ encoded in $N$ bits, $P$ produces a proof of length at most $(N+1)^C$ in time $T_P(N)=2^{K(N+1)^c}$. The verifier runs in time $K(N+1)^C$ and outputs either the exact number of satisfying assignments or the rejection symbol $\bot$. Completeness requires $V(\Phi,P(\Phi))=\#\mathrm{SAT}(\Phi)$ on every valid formula. Soundness requires that every uniform randomized adversary running in any fixed polynomial in $T_P(N)$ has only negligible probability, as a function of $T_P(N)$, of generating a length-$N$ formula and a proof on which $V$ outputs an incorrect number. This card fixes the unconditional version of the source question; conditional constructions are recorded below.
--
--   Fix a polynomial-time parsable binary encoding of formulas over AND, OR and NOT. An instance lists its $n$ variables explicitly, so $n\le N$, and its formula is a finite tree with leaves among those variables and Boolean constants. The value $\#\mathrm{SAT}(\Phi)$ is the number of assignments in $\{0,1\}^n$ on which the formula evaluates to one, including choices of any listed unused variables. The answer is written in binary and has at most $n+1$ bits. Measuring resources in the full encoding length fixes the meaning of polynomial-size formulas and includes the cost of reading their descriptions.
--
--   The prover and verifier are deterministic multitape Turing machines with finite descriptions independent of input length. The proof is one finite binary string; there is no interaction, oracle, common reference string, advice, secret setup or verifier randomness. The verifier rejects malformed instances and overlong proofs. It halts within its stated bound on every input, reading at most one symbol beyond the permitted proof length to detect excess input. Increasing the fixed constant $K$ absorbs encoding and rejection overhead. The honest prover must construct its proof in the stated exponential time; mere existence of a proof with no bound on its production is insufficient.
--
--   More explicitly, for every uniform probabilistic Turing machine $A$ whose worst-case runtime on $1^N$ is at most $T_P(N)^a$ for some fixed $a\ge1$, and for every integer $d\ge1$, there is $N_{A,d}$ such that, for every $N\ge N_{A,d}$,
--
--
--   $$
--   \Pr_{(\Phi,\pi)\leftarrow A(1^N)}\bigl[\Phi\text{ is valid},\ |\Phi|=N,\ V(\Phi,\pi)\notin\{\#\mathrm{SAT}(\Phi),\bot\}\bigr]\le T_P(N)^{-d}.
--   $$
--
--
--   Probability is over independent fair random bits used by $A$. Any output that is not a valid formula/proof pair is a failed attack. The adversary chooses both the formula and its proof, knows $P,V$, and has no nonuniform advice or auxiliary input. The polynomial exponent $a$ may be arbitrarily large and is not fixed by the protocol. Negligibility is measured in the honest prover's time, rather than merely inverse polynomial in the formula length. The constants $c,C,K$ and the two machines must be fixed before quantifying over adversaries and accuracy exponents.
--
--   Give a complete mathematically correct Lean-checked proof that such a system exists, including all completeness, uniformity, running-time and soundness requirements, or prove that no such system exists. A positive answer must be unconditional. A construction assuming a conjectured hard function is progress but does not settle this selected version. Randomized verification, interaction, a setup string, soundness only against polynomial-in-input-length adversaries, or an unbounded honest prover changes the question.
-- source:
--   TCS-1138, Polynomial-time computationally sound verification of \(\#\mathrm{SAT}\), formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-1138. Lijie Chen; Roei Tell New ways of studying the BPP = P conjecture, Section 4.3, Theorem 4.4 and Open Problem 4.5: computationally sound verification of exact counting; the theorem specifies the honest prover and uniform adversary. https://eccc.weizmann.ac.il/report/2023/094/. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Protocols.lean (Atlas500.B.tcs1138).

import Definitions.hex_55.hex_1d.Def_TCS500_B_Crypto

theorem TCS500.Atlas.TCS1138 :
    Atlas500.B.tcs1138 := by sorry
