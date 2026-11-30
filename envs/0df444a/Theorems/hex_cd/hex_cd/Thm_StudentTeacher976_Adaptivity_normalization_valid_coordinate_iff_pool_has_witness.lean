-- Prove2me | Theorems.hex_cd.hex_cd.Thm_StudentTeacher976_Adaptivity_normalization_valid_coordinate_iff_pool_has_witness
-- name    : StudentTeacher976.Adaptivity.normalization_valid_coordinate_iff_pool_has_witness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T16:23:36.467872+00:00
-- url     : https://prove2.me/theorems/cdcd5fed-0c89-5c00-92ba-c312291e35bf
-- title:
--   A normalized coordinate is valid exactly when its old pool has a witness
-- statement:
--   Fix a witness presentation $W$, tuple student $f$, input tuple $X$, round $t$ and preceding history $H$. Let $Z$ be any row of the normalized candidate batch, and let $j$ be a present coordinate of that row. Then the normalized coordinate is a valid witness exactly when the old pool contains a valid witness:
--
--   $$\operatorname{Valid}_W(X_j,Z_j)\quad\Longleftrightarrow\quad
--   \exists w\in\{z_j:z\in\operatorname{flatten}(H)\}\cup\{Y_j:Y\in f(X,t,H)\},\quad\operatorname{Valid}_W(X_j,w).$$
--
--   No common row-length, legal-history or winning premise is required; only $j<|Z|$ is assumed. The pool includes previous replies followed by current raw guesses. All indexed coordinates, including those of the input tuple, use the empty-word default when absent. The equivalence gives an exact account of how normalization shares known valid coordinate witnesses without creating a valid value absent from the pool.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p20 normalized students sharing known witnesses among simultaneous candidates; mission first-valid normalization from preceding replies and current guesses. Derived exact coordinate-validity equivalence with the original pool, retaining the local in-row index condition.

import Definitions.hex_82.hex_3c.Def_StudentTeacher976_Adaptivity_Witness
set_option autoImplicit false
open StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.normalization_valid_coordinate_iff_pool_has_witness {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (X : List Word) (t : ℕ) (H : List (List TupleReply))
    (Z : List Word) (hZ : Z∈normalize W f X t H) (j : ℕ) (hj : j<Z.length) :
    ValidWitness W (X.getD j []) (Z.getD j []) ↔
      ∃ w∈(H.flatten.map fun z => z.2.getD j []) ++ ((f X t H).map fun Y => Y.getD j []),
        ValidWitness W (X.getD j []) w := by sorry
