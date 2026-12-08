-- Prove2me | Theorems.hex_d7.hex_05.Thm_TCS500_Atlas_TCS7192
-- name    : TCS500.Atlas.TCS7192
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:52:28.274181+00:00
-- url     : https://prove2.me/theorems/d7056830-319e-5df1-8b46-362ad689bb7c
-- title:
--   Decidability of multiplicative-exponential linear logic and branching VASS reachability (TCS-7192)
-- statement:
--   Is provability decidable in propositional multiplicative-exponential linear logic (MELL)? Given a finite sequent $\Gamma$, the algorithm must halt and decide whether $\vdash\Gamma$ has a derivation in the calculus below. Equivalently, is exact reachability decidable for branching vector addition systems with states (branching VASS)? Given a finite system of input dimension $d$ and a target $q(x)$, decide whether a finite derivation tree has root $q(x)$.
--
--   MELL. Use finite formula trees. Leaves are atoms $p_i$, their dual literals $p_i^\perp$ for $i\ge 0$, or units $1,\bot$. The constructors are tensor $A\otimes B$, par (⅋), written $A\mathbin{\mathrm{par}}B$, and the modalities $!A,?A$, with arbitrary nesting. A sequent is a finite multiset of formulas. A comma denotes multiset union. The one-sided cut-free calculus has two axioms, $\vdash p_i,p_i^\perp$ and $\vdash 1$. From $\vdash\Gamma,A$ and $\vdash\Delta,B$, tensor derives $\vdash\Gamma,\Delta,A\otimes B$. From $\vdash\Gamma,A,B$, par derives $\vdash\Gamma,A\mathbin{\mathrm{par}}B$. From $\vdash\Gamma$, the unit rule derives $\vdash\Gamma,\bot$. Dereliction takes $\vdash\Gamma,A$ to $\vdash\Gamma,?A$. Weakening takes $\vdash\Gamma$ to $\vdash\Gamma,?A$. Contraction takes $\vdash\Gamma,?A,?A$ to $\vdash\Gamma,?A$. Promotion takes $\vdash ?\Gamma,A$ to $\vdash ?\Gamma,!A$, where every formula in $?\Gamma$ has outermost symbol $?$. Contexts may be empty. A derivation is a finite tree built from these rules. Input sequents list the formula trees explicitly with binary atom indices.
--
--   Branching VASS. The input specifies a finite nonempty state set $Q$, a dimension $d\ge 1$, and finitely many rules $(S,a,q)$ with $S\subseteq Q$, $a\in\mathbb Z^d$, and $q\in Q$. A configuration $q(x)$ has $x\in\mathbb N^d$, with zero allowed. To apply a rule, supply a child $s(x_s)$ for each $s\in S$. The parent is $q(a+\sum_{s\in S}x_s)$, provided every output coordinate is nonnegative. An empty $S$ gives a leaf $q(a)$ under the same condition. A target is reachable if it occurs at the root of a finite tree of rule applications. Rules may be reused. The system, child-state sets and target are explicit, and all coordinates are in binary.
--
--   Give a decision procedure for either formulation and prove that it halts and answers correctly on every valid input, or prove undecidability. The established reductions carry either answer to the other formulation. The reachability target is exact and the dimension is part of the input.
-- source:
--   TCS-7192, Decidability of multiplicative-exponential linear logic and branching VASS reachability, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7192. Clotilde Bizière; Thibault Hilaire; Jérôme Leroux; Grégoire Sutre On the Reachability Problem for Two-Dimensional Branching VASS, MFCS 2025, paper 22, abstract and Section 1; inter-reducibility with MELL and the two-dimensional restriction; DOI 10.4230/LIPIcs.MFCS.2025.22 https://drops.dagstuhl.de/storage/00lipics/lipics-vol345-mfcs2025/html/LIPIcs.MFCS.2025.22/LIPIcs.MFCS.2025.22.html. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Trees.lean (AtlasA.TCS7192).

import Definitions.hex_5e.hex_8f.Def_TCS500_A_Streams

theorem TCS500.Atlas.TCS7192 :
    AtlasA.TCS7192 := by sorry
