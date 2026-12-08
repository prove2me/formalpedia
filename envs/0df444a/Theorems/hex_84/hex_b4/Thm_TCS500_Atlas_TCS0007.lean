-- Prove2me | Theorems.hex_84.hex_b4.Thm_TCS500_Atlas_TCS0007
-- name    : TCS500.Atlas.TCS0007
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:24.960706+00:00
-- url     : https://prove2.me/theorems/84b41f4f-c38d-5c32-8483-ed8de5cfc411
-- title:
--   Matrix multiplication exponent two (TCS-0007)
-- statement:
--   Does the matrix multiplication exponent over $\mathbb C$ equal two? Precisely, writing $s(n)$ for the minimum arithmetic gate count of an exact circuit multiplying two $n\times n$ complex matrices, is it true that
--
--   $$
--   \forall\varepsilon>0\ \exists C_\varepsilon>0\ \forall n\in\mathbb N_{\ge2},\qquad s(n)\le C_\varepsilon n^{2+\varepsilon}?
--   $$
--
--    The circuit family and its constants may depend on $\varepsilon$; an $O(n^2)$ bound is not required.
--
--   For each integer $n\ge2$, the inputs are the $2n^2$ independent complex variables $a_{ij},b_{ij}$, with $1\le i,j\le n$. The required $n^2$ outputs are the polynomials $c_{ij}=\sum_{t=1}^n a_{it}b_{tj}$. Use an [arithmetic circuit](https://vaclavrozhon.github.io/atlas/definitions.html#arithmetic-circuits) over $\mathbb C$, with input variables, arbitrary field constants, and binary addition, subtraction and multiplication gates. Multiple uses of a previously computed value are allowed. Each ordered output position $(i,j)$ designates a node whose polynomial is exactly $c_{ij}$, so one circuit must be correct on every pair of complex matrices. Circuit topology and constants may depend on n, but not on the matrix entries. Size is the number of arithmetic gates, including gates operating on constants; source nodes and output designations have zero cost. No division, comparison, branching, randomness, approximation or test of the input values is permitted. This is a nonuniform algebraic model: a separate finite circuit may be chosen for each n, with no required algorithm generating the circuits or their constants. Scalar arithmetic is exact, and costs of representing complex numbers in bits are outside the model. The number of gates differs only by a constant factor from the source’s binary-circuit wire measure, and allowing an explicit subtraction gate also changes size by at most a constant factor; neither changes the exponent. Define s(n) as the least size among correct circuits. This minimum exists because the elementary multiplication formula gives a circuit, and sizes are nonnegative integers. The n squared output polynomials are distinct and none is a source polynomial, so each needs a distinct arithmetic gate and $s(n)\ge n^2$. The elementary upper bound $s(n)\le2n^3$ makes the exponent set nonempty and gives $2\le\omega\le3$. The infimum need not be attained. Specifically, $\omega\le u$ means that for every real $\varepsilon>0$ there is a real $C_\varepsilon>0$ such that $s(n)\le C_\varepsilon n^{u+\varepsilon}$ for every integer n at least two. A lower bound $\omega\ge\ell$ means that for every real $\tau<\ell$ and C>0 there is an integer n at least two with $s(n)>Cn^\tau$. These quantified bounds do not demand a circuit family attaining the endpoint exponent or a pointwise lower bound at that endpoint. The binary target is $\omega=2$, with the positive-slack convention just stated.
--
--   Prove in Lean that for each $\varepsilon>0$ there is an upper bound $C_\varepsilon n^{2+\varepsilon}$ on the specified arithmetic-circuit size over $\mathbb C$, or show that some positive $\varepsilon$ admits no such bound.
-- source:
--   TCS-0007, Matrix multiplication exponent two, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0007. Volker Strassen Gaussian elimination is not optimal, Numerische Mathematik 13, 354–356 (1969), publisher bibliographic record; the seven-product exponent is also described in Wigderson, Section 12.3, pp. 149–150 of the 2018 draft. https://doi.org/10.1007/BF02165411. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Circuits.lean (TCS500.Full.D.matrixMultTwo).

import Definitions.hex_72.hex_be.Def_TCS500_D_Foundations

theorem TCS500.Atlas.TCS0007 :
    TCS500.Full.D.matrixMultTwo := by sorry
