-- Prove2me | Theorems.hex_ae.hex_d6.Thm_RamanujanLiftTower136_Tower_conjugate_is_adjugate
-- name    : RamanujanLiftTower136.Tower.conjugate_is_adjugate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:48:58.916349+00:00
-- url     : https://prove2.me/theorems/aed6b2f2-d3ed-5281-b3e8-8a60039bf69b
-- title:
--   §7.2 step 2: $\psi(\bar x)=\mathrm{adj}\,\psi(x)$ and $\mathrm{tr}\,\psi(x)=\mathrm{trd}(x)$
-- statement:
--   This justifies step 2 of the local adjacency oracle in Section 7.2: after the matrix $\psi(x_j)$ is reconstructed from its integer coordinates, the neighbor matrix $g_j=\psi(\bar x_j)$ is obtained by taking the adjugate.
--
--   **Setting.** Let $\psi:D\to M_2(\mathbb Q_2)$ be the splitting (3.8), extended $F$-linearly through the dyadic embedding $F\hookrightarrow\mathbb Q_2$. Let $\bar x$ be quaternion conjugation and $\operatorname{trd}(x)=x+\bar x$ the reduced trace.
--
--   **Statement.** For every $x\in D$:
--
--   1. **Conjugation is the adjugate.**
--   $$\psi(\bar x)=\operatorname{adj}\psi(x)=\begin{pmatrix}\psi(x)_{22}&-\psi(x)_{12}\\-\psi(x)_{21}&\psi(x)_{11}\end{pmatrix}.$$
--
--   2. **Reduced trace is matrix trace.**
--   $$\operatorname{tr}\psi(x)=\operatorname{trd}(x).$$
--
--   Together with $\det\psi(x)=\operatorname{nrd}(x)$, this is the splitting statement "reduced trace and norm become matrix trace and determinant" of Proposition 3.1. In the oracle, $g_j=\operatorname{adj}\psi(x_j)$ requires no division, so no binary precision is lost.
--
--   **Formalization Note** `psi`, `conjugate`, `trd`, `embedDyadic` are the platform definitions; `Matrix.adjugate` is Mathlib's adjugate.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 7.2, step 2: 'Reconstruct the matrix of x_j from its eight integer coordinates ... Take the matrix adjugate to obtain g_j = ψ(x̄_j) modulo 2^{k+1}'; Proposition 3.1: 'Under this isomorphism reduced norm and reduced trace become determinant and matrix trace.'

import Definitions.hex_64.hex_61.Def_RamanujanLiftTower136_Tower_Construction

namespace RamanujanLiftTower136.Tower
theorem conjugate_is_adjugate :
    (∀ x : D, psi (conjugate x) = (psi x).adjugate) ∧
    (∀ x : D, Matrix.trace (psi x) = embedDyadic (trd x)) := by sorry
end RamanujanLiftTower136.Tower
