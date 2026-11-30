-- Prove2me | Theorems.hex_80.hex_20.Thm_StudentTeacher976_Adaptivity_normalization_coordinate_values_have_origins
-- name    : StudentTeacher976.Adaptivity.normalization_coordinate_values_have_origins
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T16:19:53.986105+00:00
-- url     : https://prove2.me/theorems/8020c988-a881-5c97-ae04-8469902ba1ea
-- title:
--   Every normalized coordinate value comes from a prior reply or current guess
-- statement:
--   Fix a witness presentation $W$, tuple student $f$, input tuple $X$, round $t$ and prior reply history $H$. Let $Z$ be any row in the normalized current batch. For every coordinate index $j$, its value comes from a previous reply tuple or a current raw candidate row:
--
--   $$Z_j\in\{z_j:z\in\operatorname{flatten}(H)\}\cup\{Y_j:Y\in f(X,t,H)\}.$$
--
--   Coordinates outside a row use the empty-word default, including the corresponding coordinates in the two origin lists. The statement requires no validity, row-shape, history-shape or winning premise. It proves that the operational normalizer selects existing coordinate values and is useful for transferring exact-length bounds from legal histories and raw candidate batches.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p20 normalized students sharing witnesses derived from the teacher; mission first-valid normalization using previous reply tuples and current guesses. Derived coordinate-value origin property, including default coordinates in arbitrary batches.

import Definitions.hex_82.hex_3c.Def_StudentTeacher976_Adaptivity_Witness
set_option autoImplicit false
open StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.normalization_coordinate_values_have_origins {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (X : List Word) (t : ℕ) (H : List (List TupleReply))
    (Z : List Word) (hZ : Z∈normalize W f X t H) (j : ℕ) :
    Z.getD j []∈(H.flatten.map fun z => z.2.getD j []) ++ ((f X t H).map fun Y => Y.getD j []) := by sorry
