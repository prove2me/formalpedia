-- Prove2me | Theorems.hex_6c.hex_af.Thm_StudentTeacher976_Adaptivity_auxiliary_graph_sigma_iff_complement_sigma
-- name    : StudentTeacher976.Adaptivity.auxiliary_graph_sigma_iff_complement_sigma
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T08:54:28.30316+00:00
-- url     : https://prove2.me/theorems/6caf6798-5816-5900-832c-a82ba6c626f1
-- title:
--   The canonical witness-tuple graph is next-Sigma exactly when the language complement is
-- statement:
--   Let $W$ be an original-level oracle-verifiable witness presentation of a language $L$, at hierarchy level $i$. Let $r$ satisfy the source's admissible round-function assumptions, and let $R_{W,r}$ be the canonical raw witness-tuple relation from §3.1. Write
--
--   $$G_{W,r}=\{\langle x,y\rangle:R_{W,r}(x,y)\}.$$
--
--   Then
--
--   $$G_{W,r}\in\Sigma_{i+1}^p\quad\Longleftrightarrow\quad L^{\mathrm c}\in\Sigma_{i+1}^p.$$
--
--   This concerns the graph of the underlying relation, including its off-construction input branch and rejection of malformed answer encodings. It holds at every hierarchy level and includes the empty input. No language-hardness, completeness or advice hypothesis is imposed.
--
--   The characterization identifies exactly when the source witness-tuple relation has a next-level positive graph presentation. It does not identify graph positivity with bounded-round Student–Teacher solvability, and it does not assert either side from the mission's decision-advice hardness assumption.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned STOC2027 submission976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, §3.1 p19 displayed witness-tuple relation Φ and its graph, AppendixA pp39–40 exact fixed-point size conversion. Derived graph-complexity characterization of that source relation: repeated equal blocks for the reverse direction and positive/negative coordinate certificates for the forward direction. Hierarchy closure interfaces follow Arora–Barak, https://theory.cs.princeton.edu/complexity/phchap.pdf, §5.2 Definition5.4 printedp93/PDFp5.

import Definitions.hex_d5.hex_d6.Def_StudentTeacher976_Adaptivity_Auxiliary
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.auxiliary_graph_sigma_iff_complement_sigma {i : ℕ} {L : Language}
    (W : WitnessPresentation i L) (r : ℕ→ℕ) (hr : AdmissibleRounds r) :
    (({s : Word | ∃ x y,s=tup [x,y] ∧ auxiliaryRelation W r x y} : Language)∈StudentTeacher976.Adaptivity.Sigma (i+1)) ↔
      Lᶜ∈StudentTeacher976.Adaptivity.Sigma (i+1) := by sorry
