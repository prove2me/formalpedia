-- Prove2me | Theorems.hex_b1.hex_e1.Thm_TCS500_Atlas_TCS7224
-- name    : TCS500.Atlas.TCS7224
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:38.339136+00:00
-- url     : https://prove2.me/theorems/b1e15c71-291d-55c3-ba87-d0f9e04baae2
-- title:
--   Polynomial-time computation of addition-chain length (TCS-7224)
-- statement:
--   Do there exist constants $K>0$, $a\in\mathbb N$ and one deterministic multitape Turing machine that, on every positive integer $n$ supplied in binary, outputs the exact shortest addition-chain length $\ell(n)$ in binary within $K(b+1)^a$ steps, where $b=\lfloor\log_2 n\rfloor+1$ is the input length?
--
--   An addition chain for $n\ge1$ is a finite strictly increasing sequence of positive integers
--
--
--   $$
--
--   1=a_0<a_1<\cdots<a_r=n
--
--   $$
--
--
--   such that for every $i\in\{1,\ldots,r\}$ there exist indices $j,k\in\{0,\ldots,i-1\}$ with $a_i=a_j+a_k$. The two indices may coincide, and an earlier entry may be reused any number of times. The length is the number $r$ of additions, not the number $r+1$ of entries. Define $\ell(n)$ as the minimum such length; in particular, $\ell(1)=0$. The only initially available number is $1$. Subtraction, division, multiplication of chain entries and additional initial constants are not chain operations. The sum need not use the immediately preceding entry.
--
--   The machine receives just the ordinary binary expansion of $n$, with no leading zeros. Its output is the ordinary binary expansion of the integer $\ell(n)$, with $0$ written as a single zero bit. The same finite program and constants must work for all valid inputs. The program has the usual unrestricted finite alphabet and binary work tapes of a multitape Turing machine, but all work, input reads and output writing count in its worst-case step bound. It has no advice, oracle, random bits or uncharged preprocessing. Invalid input strings must be rejected within the same bound with $b$ interpreted as their string length. No addition chain or auxiliary number-theoretic data are supplied.
--
--   The requested machine may use any deterministic computation to find the length; the restrictions on chain operations define the quantity being optimized, rather than restricting the machine's internal calculations. The output is only the optimal length, not a chain attaining it. The input is a single binary target, not a list of targets and not a unary string of length $n$.
--
--   Give a complete mathematically correct Lean proof of an algorithm and fixed polynomial bound satisfying the exact-output task for every $n\ge1$, or a complete Lean proof that no such algorithm exists. Exact integer output is part of this computational existence question, not an extra accuracy restriction on a numerical-value benchmark. A fast approximation, a heuristic, polynomial time in $n$ instead of its bit length, or a result for special targets does not meet the stated guarantee. Hardness for a single target under an additional hypothesis settles the negative answer only with a proof of that hypothesis. Hardness for several prescribed targets addresses a different input problem.
-- source:
--   TCS-7224, Polynomial-time computation of addition-chain length, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7224. Jeff Erickson Algorithms, Current author-hosted Chapter 1, Recursion; Exponentiation section, PDF pages 23–24, especially the open question on PDF page 24; supersedes the earlier card’s 2015 collected-notes locator https://jeffe.cs.illinois.edu/teaching/algorithms/book/01-recursion.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Arithmetic.lean (TCS500.Full.D.additionChain).

import Definitions.hex_72.hex_be.Def_TCS500_D_Foundations

theorem TCS500.Atlas.TCS7224 :
    TCS500.Full.D.additionChain := by sorry
