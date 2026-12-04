-- Prove2me | Theorems.hex_6a.hex_6a.Thm_NodeStableProj_Main_prog_pre_spec
-- name    : NodeStableProj.Main.prog_pre_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T19:45:33.715578+00:00
-- url     : https://prove2.me/theorems/6a6a76de-c4b0-5b81-ab5c-ea434d273846
-- title:
--   Preprocessing of the projection program: the edge list is normalised and sorted in place
-- statement:
--   Let `P` contain `preB` at position 0. Let the integer memory `I` have `I[2] = n`, `I[3] = m` and a list `l` of `m` integer pairs stored from address `4+n`. Starting at position 0 with all registers and pointers zero, real memory `M` and tape cursor 0, within `41 + 26m + 47·m·⌈log₂ m⌉` steps the machine reaches position 109 with all registers and pointers again zero, real memory `M`, cursor 0, and an integer memory `I'` such that from address `4+n` is stored a lexicographically sorted list `L` which is a permutation of the pairs of `l`, each replaced by (min, max); moreover `I'` agrees with `I` at every address `z < 4+n` and at `z = 4+n+2m`.
-- source:
--   Theorem 3.5, Lemma B.1 and Appendices B and C of "Node Differential Privacy via Node-Stable Graph Projections" (STOC 2027 submission 1257), pp. 12, 30-35, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1257.pdf

import Mathlib
import Definitions.hex_20.hex_54.Def_NodeStableProj_Main_ReleaseProgCore

open MeasureTheory SmaleNinth
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG NodeStableProj.ReleaseProgE

namespace NodeStableProj.Main

theorem prog_pre_spec {P : Program} {t : ℕ → unitInterval} {M : ℤ → ℝ}
    (hP : At P 0 preB) (n : ℕ) (l : List (ℤ × ℤ)) (I : ℤ → ℤ) (h2 : I 2 = n)
    (h3 : I 3 = l.length) (harr : Arr I (4 + n) l) :
    To P t (41 + 26 * l.length + 47 * l.length * Nat.clog 2 l.length)
      (mk 0 (fun _ => 0) (fun _ => 0) M I 0)
      (fun st => ∃ I' L, st = mk 109 (fun _ => 0) (fun _ => 0) M I' 0 ∧
        L.Perm (l.map normZ) ∧ Srt L ∧ Arr I' (4 + n) L ∧
        (∀ z : ℤ, z < 4 + n ∨ z = 4 + n + 2 * l.length → I' z = I z)) := by sorry

end NodeStableProj.Main
