-- Prove2me | Theorems.hex_66.hex_6c.Thm_TCS500_Atlas_TCS7485
-- name    : TCS500.Atlas.TCS7485
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:56:31.290765+00:00
-- url     : https://prove2.me/theorems/666c504d-7925-51b4-91c6-3889a0859598
-- title:
--   A single hard-core uniqueness threshold on the square lattice (TCS-7485)
-- statement:
--   Is there a finite $\lambda_c>0$ such that the hard-core model on $\mathbb Z^2$ has a unique Gibbs measure for every $0<\lambda<\lambda_c$ and more than one for every $\lambda>\lambda_c$?
--
--   Join vertices of $\mathbb Z^2$ at Manhattan distance one. A configuration $\eta\in\{0,1\}^{\mathbb Z^2}$ is admissible if adjacent vertices are never both occupied. Given a finite $\Lambda\subset\mathbb Z^2$ and an admissible exterior configuration $\tau$, assign each compatible interior configuration $\xi$ probability $\lambda^{\sum_{v\in\Lambda}\xi(v)}/Z_{\Lambda,\tau}$, where the normalizing factor sums these weights. Incompatible configurations have probability zero.
--
--   A Gibbs measure is supported on admissible configurations and has these conditional laws almost surely for every finite $\Lambda$. Uniqueness and multiplicity range over all Gibbs measures, including measures without translation invariance. The question leaves behavior at $\lambda=\lambda_c$ open and asks only for existence of the threshold.
--
--   Give a complete Lean-checked proof of the stated proposition or its negation for the specified model. A numerical estimate of a candidate transition point, or separated small-activity and large-activity theorems, does not establish the single-threshold statement.
-- source:
--   TCS-7485, A single hard-core uniqueness threshold on the square lattice, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7485. Antonio Blanca; Yuxuan Chen; David Galvin; Dana Randall; Prasad Tetali Phase Coexistence for the Hard-Core Model on Z², Version 2, abstract and Gibbs-measure definitions. https://arxiv.org/abs/1611.01115. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Lattice.lean (Atlas500.GroupC.TCS7485).

import Definitions.hex_7b.hex_22.Def_TCS500_C_Algorithms

theorem TCS500.Atlas.TCS7485 :
    Atlas500.GroupC.TCS7485 := by sorry
