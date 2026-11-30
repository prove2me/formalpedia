-- Prove2me | Theorems.hex_be.hex_84.Thm_StudentTeacher976_Adaptivity_normalization_synchronizes_witness_coverage
-- name    : StudentTeacher976.Adaptivity.normalization_synchronizes_witness_coverage
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:31:12.317521+00:00
-- url     : https://prove2.me/theorems/be8488d1-5666-55c1-ac6d-8735655a16c2
-- title:
--   Normalized simultaneous guesses share valid-witness coverage
-- statement:
--   Let $W$ be a bounded witness presentation and let $f$ be a tuple student. Fix an input tuple $X$, a round $t$ and a prior reply history $H$. Assume every current raw candidate tuple has the same number of coordinates as $X$.
--
--   For every coordinate $j<|X|$ and every candidate $Y$ in the source-normalized simultaneous batch, one has
--
--   $$
--   \operatorname{Valid}_W(X_j,Y_j)
--   \quad\Longleftrightarrow\quad
--   \exists V\in\operatorname{normalize}_W(f)(X,t,H)\;
--   \operatorname{Valid}_W(X_j,V_j).
--   $$
--
--   Thus valid-witness coverage at a coordinate is shared by every normalized candidate in the current batch. The normalization pool includes both previously supplied witnesses and all current simultaneous guesses.
--
--   The history need not be legal and no uniformity, winning-student, teacher, or hardness hypothesis is required for this structural statement. An empty normalized batch has no candidate to which the assertion applies. This interface isolates the source's observation that witnesses found in different current guesses can be combined into one correct tuple.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission#976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p.20, normalized students and the fixed-teacher paragraph: when the current queries collectively cover every positive coordinate, their verified witnesses can be combined into one correct tuple. Derived structural invariant of the published source normalization; not an arbitrary-presentation normalization theorem.

import Definitions.hex_82.hex_3c.Def_StudentTeacher976_Adaptivity_Witness
set_option autoImplicit false
open StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.normalization_synchronizes_witness_coverage {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (X : List Word) (t : ℕ) (H : List (List TupleReply))
    (hshape : ∀ Y∈f X t H,Y.length=X.length)
    (j : ℕ) (hj : j<X.length) (Y : List Word) (hY : Y∈normalize W f X t H) :
    ValidWitness W (X.getD j []) (Y.getD j []) ↔
      ∃ V∈normalize W f X t H,ValidWitness W (X.getD j []) (V.getD j []) := by sorry
