-- Prove2me | Theorems.hex_b4.hex_01.Thm_TCS500_Atlas_TCS6620
-- name    : TCS500.Atlas.TCS6620
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:36.631208+00:00
-- url     : https://prove2.me/theorems/b401e678-7178-5a7c-9eef-b24b4c2c7317
-- title:
--   Vinogradov’s least quadratic nonresidue conjecture (TCS-6620)
-- statement:
--   For an odd prime $p$, let $n(p)$ be the least positive quadratic nonresidue modulo $p$, defined below. Is it true, unconditionally, that
--
--
--   $$
--   \forall\varepsilon\in\mathbb R_{>0}\ \exists P_\varepsilon\in\mathbb N\ \forall p\ge P_\varepsilon\text{ odd prime},\qquad n(p)\le p^{\varepsilon}?
--   $$
--
--
--   Equivalently, is $n(p)=p^{o(1)}$ as $p$ tends to infinity through the odd primes? The threshold may depend on $\varepsilon$, but not on the prime. No unproved analytic hypothesis is assumed.
--
--   For integers $a,b$ and a positive integer $p$, the congruence $a\equiv b\pmod p$ means that $p$ divides $a-b$. An integer $a\in\{1,\ldots,p-1\}$ is a quadratic residue modulo $p$ if there exists $x\in\{0,\ldots,p-1\}$ with $x^2\equiv a\pmod p$; otherwise it is a quadratic nonresidue. Define
--
--
--   $$
--   n(p)=\min\{a\in\{1,\ldots,p-1\}:\forall x\in\{0,\ldots,p-1\},\ x^2\not\equiv a\pmod p\}.
--   $$
--
--
--   For an odd prime, exactly half of its nonzero residue classes are squares, so the set is nonempty. Representatives are ordered as ordinary positive integers; this is not the least absolute value among positive and negative representatives. Multiples of $p$ are not counted as nonresidues.
--
--   The domain is all odd primes, not composite moduli, almost all primes, or one prescribed congruence class. The prime $2$ is omitted because every nonzero residue modulo $2$ is a square. Real powers have the convention $p^\varepsilon=\exp(\varepsilon\log p)$, where $\log$ is the natural logarithm.
--
--   The statement can equivalently be expressed using only integer powers:
--
--
--   $$
--   \forall k\in\mathbb N_{\ge1}\ \exists P_k\in\mathbb N\ \forall p\ge P_k\text{ odd prime},\qquad n(p)^k\le p.
--   $$
--
--
--   Likewise, the subpolynomial notation means $\lim_{p\to\infty,\ p\ \mathrm{prime}}\log n(p)/\log p=0$. The source writes $n(p)=O_\varepsilon(p^\varepsilon)$; since its claim quantifies over every positive exponent, the implicit constant can be absorbed by using a smaller exponent and increasing the threshold. The unit-leading-constant formulation above is therefore equivalent. The conjecture asks for existence of the thresholds, without an extra requirement to compute them effectively.
--
--   Give a complete mathematically correct Lean-checked proof of the displayed universal statement, or a Lean-checked refutation. A refutation must establish a fixed $\varepsilon_0>0$ and arbitrarily large odd primes $p$ with $n(p)>p^{\varepsilon_0}$. A finite numerical exception cannot refute an eventual bound. A result for almost all primes, a bound with one fixed positive exponent, or a theorem assuming GRH or Elliott–Halberstam is insufficient without also proving the necessary hypothesis.
-- source:
--   TCS-6620, Vinogradov’s least quadratic nonresidue conjecture, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6620. Terence Tao The Elliott–Halberstam conjecture implies the Vinogradov least quadratic nonresidue conjecture, Algebra & Number Theory 9, 1005–1034; checked version 3, 13 January 2015, Conjecture 1.1, bounds (1.1)–(1.2), and Theorem 1.3. DOI 10.2140/ant.2015.9.1005. https://arxiv.org/abs/1410.7073. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Arithmetic.lean (TCS500.Full.D.leastNonresidue).

import Definitions.hex_72.hex_be.Def_TCS500_D_Foundations

theorem TCS500.Atlas.TCS6620 :
    TCS500.Full.D.leastNonresidue := by sorry
