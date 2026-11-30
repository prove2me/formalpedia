-- Prove2me | Theorems.hex_95.hex_bc.Thm_LatticePrepro_ThreeSAT_explicit_lattice_gap
-- name    : LatticePrepro.ThreeSAT.explicit_lattice_gap
-- status  : Proved
-- author  : @WizardOfMenlo
-- created : 2026-11-20T00:16:32.451048+00:00
-- url     : https://prove2.me/theorems/95bc8169-c119-4f38-a9dd-1041794d982f
-- title:
--   Theorem 5.1 (lattices, 3SAT) for the paper's lattice — gap $M^{1/s-\varepsilon}$ with $M\le n^{C}$
-- statement:
--   Instances of 3SAT on $v$ variables are encoded as bit strings of length $n=(2v)^{3}$, one bit per possible clause, and $V_v$ is the quadratic verifier of the 3SAT verifier circuit over the relevant prime field. Tables for $V_v$ consist of a base and an explicit moment representation (Theorem A.8) in the ranges of the proof of Theorem 4.8; they do not depend on the instance.
--
--   **Lattices.** For every real $p'\ge1$ or $p'=\infty$, with $s=\min\{p',2\}$, and every $0<\varepsilon<1/s$, there is $C\in\mathbb N$ such that for every $v\ge1$ there are tables $T$ for $V_v$ over $\mathbb F_2$ for which the following holds. Let $\Lambda\subseteq\mathbb Z^{M}$ be the lattice of Lemma 3.12 for the fixed linear system of $T$, with its integer targets $t_x$ and its radius $R$. Then $1\le M\le n^{C}$, $R\ge1$, $N\cdot\mathbb Z^{M}\subseteq\Lambda$ for some integer $N>0$, and
--   $$x\ \text{satisfiable}\ \Longrightarrow\ \operatorname{dist}_{p'}(t_x,\Lambda)\le R,\qquad x\ \text{unsatisfiable}\ \Longrightarrow\ \operatorname{dist}_{p'}(t_x,\Lambda)>M^{1/s-\varepsilon}\cdot R .$$
--
--   This is the lattice half of Theorem 5.1 for the lattice that the paper constructs. The existence form of this statement only asserts that some code or lattice with targets has the gap. Since the Lean statement does not require the targets to be computable, that form is satisfied by a construction unrelated to the paper, in which the target records whether $x$ is in the language. Here the code, the lattice and the targets are the ones the paper constructs.
--
--   **Formalization Note.** Only the tables are asserted to exist; the code, the lattice, the targets and the radius are defined from them, and the instance enters through the right-hand side $b_x$ of the fixed linear system alone. Polynomial-time computability of the code, the lattice and the targets is not formalized. The target uses a solution of $Av=b_x$ picked by classical choice, where the paper uses Gaussian elimination; the distance from the target to the code does not depend on the solution. The description lengths of Theorem 5.1 are not formalized either.
-- source:
--   G. Fenzi, G. Weissenberg, Nearly Optimal Hardness for CVP and NCP with Preprocessing (STOC 2027 submission #847; IACR ePrint 2026/2634, https://eprint.iacr.org/2026/2634), Theorem 5.1 (\label{thm:approximation-hardness}), lattices, for the 3SAT verifier; Lean: LatticePrepro/Explicit.lean, LatticePrepro.ThreeSAT.explicit_lattice_gap

import Mathlib
import Definitions.hex_9b.hex_05.Def_LatticePrepro_Basic_Blocks
import Definitions.hex_30.hex_99.Def_LatticePrepro_Reduction_LinearSystem
import Definitions.hex_9f.hex_be.Def_LatticePrepro_Conversions_Codes
import Definitions.hex_44.hex_93.Def_LatticePrepro_Conversions_Codes_Ext
import Definitions.hex_42.hex_39.Def_LatticePrepro_Conversions_ConstructionA
import Definitions.hex_de.hex_23.Def_LatticePrepro_Conversions_ConstructionA_Ext
import Definitions.hex_4d.hex_be.Def_LatticePrepro_Conversions_Hadamard
import Definitions.hex_e4.hex_ee.Def_LatticePrepro_Conversions_Hadamard_Ext
import Definitions.hex_4a.hex_8a.Def_LatticePrepro_Conversions_Padding
import Definitions.hex_d3.hex_b6.Def_LatticePrepro_Conversions_Lattices
import Definitions.hex_b5.hex_65.Def_LatticePrepro_Conversions_Lattices_Ext
import Definitions.hex_94.hex_48.Def_LatticePrepro_Lattices_Distance
import Definitions.hex_a3.hex_33.Def_LatticePrepro_Moments_Basic
import Definitions.hex_7e.hex_88.Def_LatticePrepro_Moments_Representation
import Definitions.hex_d3.hex_36.Def_LatticePrepro_Verifier_Quadratic
import Definitions.hex_ae.hex_f5.Def_LatticePrepro_Reduction_FixedSystem
import Definitions.hex_cc.hex_05.Def_LatticePrepro_Tables_Digits
import Definitions.hex_7c.hex_01.Def_LatticePrepro_Tables_FieldSetup
import Definitions.hex_9e.hex_26.Def_LatticePrepro_Tables_Hankel
import Definitions.hex_a5.hex_e4.Def_LatticePrepro_Tables_Construction
import Definitions.hex_79.hex_a9.Def_LatticePrepro_Tables_ElementTable
import Definitions.hex_1a.hex_fa.Def_LatticePrepro_Tables_TableSoundness
import Definitions.hex_84.hex_c8.Def_LatticePrepro_Tables_Explicit
import Definitions.hex_06.hex_f3.Def_LatticePrepro_Lattices_Mathlib
import Definitions.hex_70.hex_a6.Def_LatticePrepro_Main
import Definitions.hex_ce.hex_11.Def_LatticePrepro_Verifier_Gates
import Definitions.hex_9e.hex_6b.Def_LatticePrepro_Verifier_Circuit
import Definitions.hex_08.hex_ac.Def_LatticePrepro_Verifier_Expr
import Definitions.hex_d4.hex_07.Def_LatticePrepro_Verifier_ThreeSAT
import Definitions.hex_db.hex_e4.Def_LatticePrepro_ThreeSAT
import Definitions.hex_53.hex_6a.Def_LatticePrepro_ThreeSAT_Ext
import Definitions.hex_a9.hex_cb.Def_LatticePrepro_Explicit

open LatticePrepro
open LatticePrepro.ThreeSAT
open QuadraticVerifier

theorem LatticePrepro.ThreeSAT.explicit_lattice_gap (pn : PNorm) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1 / pn.s) :
    ∃ C : ℕ, ∀ v : ℕ, 1 ≤ v → ∃ T : (verifier 2 v).Tables (1 - pn.s * ε),
      ((T.latticeFamily pn).comap encode).HasGap pn (T.latticeRadius pn) ε (SAT v) (len v) C := by sorry
