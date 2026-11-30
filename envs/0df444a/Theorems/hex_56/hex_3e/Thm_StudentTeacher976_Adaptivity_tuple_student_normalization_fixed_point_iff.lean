-- Prove2me | Theorems.hex_56.hex_3e.Thm_StudentTeacher976_Adaptivity_tuple_student_normalization_fixed_point_iff
-- name    : StudentTeacher976.Adaptivity.tuple_student_normalization_fixed_point_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T16:15:28.379346+00:00
-- url     : https://prove2.me/theorems/563ed2f5-c69b-54c5-aaf9-c9ee80a2d295
-- title:
--   Exact coordinatewise characterization of an already normalized batch
-- statement:
--   Fix a witness presentation $W$, a tuple student $f$, an input tuple $X$, round $t$ and preceding reply history $H$. At each coordinate, form the ordered witness pool from previous reply tuples followed by the current candidate rows. Normalize by selecting its first valid witness when one exists, or by retaining the original coordinate otherwise.
--
--   The batch is unchanged by normalization if and only if every present row coordinate already equals the first valid witness of its pool whenever that pool has one:
--
--   $$\operatorname{Norm}_W(f)(X,t,H)=f(X,t,H)\quad\Longleftrightarrow\quad
--   \forall Y\in f(X,t,H)\;\forall j<|Y|\;\forall w,\ \operatorname{firstValid}(\operatorname{pool}_j)=w\Longrightarrow Y_j=w.$$
--
--   The implication on the right is required for every returned first-valid value $w$; it imposes no restriction when no valid witness exists. No row-shape, history-shape, winning or hardness premise is needed. This gives an exact coordinatewise specification of an already normalized batch, retaining the actual first-witness priority of the operational definition.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p20 normalized-student convention; mission operational first-valid normalization. Derived necessary-and-sufficient fixed-point characterization of that published normalizer, including arbitrary candidate-row lengths.

import Definitions.hex_82.hex_3c.Def_StudentTeacher976_Adaptivity_Witness
set_option autoImplicit false
open StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.tuple_student_normalization_fixed_point_iff {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (X : List Word) (t : ℕ) (H : List (List TupleReply)) :
    normalize W f X t H=f X t H ↔
      ∀ Y∈f X t H,∀ j,j<Y.length → ∀ w,
        (((H.flatten.map fun z => z.2.getD j []) ++ ((f X t H).map fun Z => Z.getD j [])).find?
          (fun v => @decide (ValidWitness W (X.getD j []) v) (Classical.propDecidable _)))=some w →
        Y.getD j []=w := by sorry
