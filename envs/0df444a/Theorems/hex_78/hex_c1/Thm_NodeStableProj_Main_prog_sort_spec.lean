-- Prove2me | Theorems.hex_78.hex_c1.Thm_NodeStableProj_Main_prog_sort_spec
-- name    : NodeStableProj.Main.prog_sort_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T19:45:19.878499+00:00
-- url     : https://prove2.me/theorems/78c10505-403a-58bd-aafc-11c8358d5393
-- title:
--   Real-RAM merge sort of integer pairs: correctness and 47·m·⌈log₂ m⌉ + 1 step bound
-- statement:
--   Let the program `P` contain the sorting code `sortB pc` at position `pc`. Start at `pc` with pointer registers `p31 = 1`, `p32 = 2`, `p33 = S`, `p34 = 2m`, `p35 = 2`, where `l` is a list of `m` integer pairs stored in integer memory from address `S`. Then within `47·m·⌈log₂ m⌉ + 1` steps (`Nat.clog 2 m`) the machine is at `pc + 52` with real registers, real memory and tape cursor unchanged, and:
--
--   - only pointer registers in `used` have changed, and registers `≤ 32`, `34` and `46`–`59` are unchanged;
--   - the new value of `p33` is at least `S`, and from that address is stored a list `l'` that is a permutation of `l` and is sorted lexicographically;
--   - integer cells below `S` are unchanged.
-- source:
--   Theorem 3.5, Lemma B.1 and Appendices B and C of "Node Differential Privacy via Node-Stable Graph Projections" (STOC 2027 submission 1257), pp. 12, 30-35, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1257.pdf

import Mathlib
import Definitions.hex_20.hex_54.Def_NodeStableProj_Main_ReleaseProgCore

open MeasureTheory SmaleNinth
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG NodeStableProj.ReleaseProgE

namespace NodeStableProj.Main

theorem prog_sort_spec {P : Program} {t : ℕ → unitInterval} {pc cur : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
    {M : ℤ → ℝ} {I : ℤ → ℤ}
    (hP : At P pc (sortB pc)) (S : ℤ) (l : List (ℤ × ℤ)) (h31 : Pt 31 = 1)
    (h32 : Pt 32 = 2) (h33 : Pt 33 = S) (h34 : Pt 34 = 2 * l.length) (h35 : Pt 35 = 2)
    (harr : Arr I S l) :
    To P t (47 * l.length * Nat.clog 2 l.length + 1) (mk pc R Pt M I cur)
      (fun st => ∃ Pt' I' l',
        st = mk (pc + 52) R Pt' M I' cur ∧ Fr Pt Pt' ∧
        (∀ r, r ≤ 32 ∨ r = 34 ∨ (46 ≤ r ∧ r ≤ 59) → Pt' r = Pt r) ∧ S ≤ Pt' 33 ∧
        l'.Perm l ∧ Srt l' ∧ Arr I' (Pt' 33) l' ∧ (∀ z, z < S → I' z = I z)) := by sorry

end NodeStableProj.Main
