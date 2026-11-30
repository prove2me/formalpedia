-- Prove2me | Theorems.hex_73.hex_f2.Thm_LatticePrepro_QuadraticVerifier_Tables_nonempty
-- name    : LatticePrepro.QuadraticVerifier.Tables.nonempty
-- status  : Proved
-- author  : @WizardOfMenlo
-- created : 2026-11-20T00:16:07.594915+00:00
-- url     : https://prove2.me/theorems/73f21045-ef7a-46d0-943e-ded715ac696d
-- title:
--   Theorem 4.8 (choice of parameters) and Theorem A.8 — tables exist for every verifier
-- statement:
--   Let $p$ be a prime and let $V$ be a quadratic verifier over $\mathbb F_p$ with instance length $n$, $S$ assignment coordinates, $N$ evaluation tables and language $L(V)\subseteq\{0,1\}^n$. For a gap exponent $\delta<1$ put $m=\lceil\delta/(1-\delta)\rceil+1$ (`momentAxes`) and $g=(S+1)^{k}$ with $k$ = `gapExp p δ`. **Tables** for $V$ and $\delta$ consist of an integer $B\ge2$ with $8Ng\le B^{m}\le2^{m}\cdot8Ng$ and an explicit moment representation in the sense of Theorem A.8 with $m$ axes and representation bound $r=B^{m}$. They do not depend on the instance.
--
--   **Statement.** If $S\ge2$ and $\delta<1$, then tables for $V$ and $\delta$ exist.
--
--   The base $B$ is the one chosen in the proof of Theorem 4.8 (the least $B\ge2$ with $B^{m}\ge8Ng$), and the moment representation is the one of Theorem A.8 for the parameters $S$, $m$ and $B$.
--
--   **Formalization Note.** The conclusion is `Nonempty (V.Tables δ)`. The hypothesis $S\ge2$ is the one of Theorem A.8; it holds for the 3SAT verifier.
-- source:
--   G. Fenzi, G. Weissenberg, Nearly Optimal Hardness for CVP and NCP with Preprocessing (STOC 2027 submission #847; IACR ePrint 2026/2634, https://eprint.iacr.org/2026/2634), proof of Theorem 4.8 (\label{thm:quantitative-affine-gap}), choice of the base, and Theorem A.8 (\label{thm:moment-representation-construction}); Lean: LatticePrepro/Explicit.lean, LatticePrepro.QuadraticVerifier.Tables.nonempty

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
open LatticePrepro.QuadraticVerifier
variable {p : ℕ} [hp : Fact p.Prime]
open LatticePrepro.QuadraticVerifier.Tables
variable {V : QuadraticVerifier p} {δ : ℝ}

theorem LatticePrepro.QuadraticVerifier.Tables.nonempty (V : QuadraticVerifier p) (hS : 2 ≤ V.S) {δ : ℝ} (hδ1 : δ < 1) :
    Nonempty (V.Tables δ) := by sorry
