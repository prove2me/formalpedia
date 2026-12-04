-- Prove2me | Theorems.hex_c0.hex_93.Thm_NodeStableProj_Main_prog_shuffle_spec
-- name    : NodeStableProj.Main.prog_shuffle_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T19:45:42.395271+00:00
-- url     : https://prove2.me/theorems/c0938c9a-b340-593f-bb89-6be15d53cace
-- title:
--   Release program: the Fisher–Yates loop completes the injection of the vertices into [N]
-- statement:
--   Let `P` contain the loop `fyB pc`, let `vs` be a duplicate-free list of `n ≤ N` vertex labels, `S ≥ 4+N`, `A ≥ S+n`, and let `I0` hold `vs` at addresses `S, …, S+n−1`. For all `i` and `K` with `i + K = n`: start at `pc` with pointers `p23 = i`, `p12 = n`, `p18 = N`, `p19 = S`, `p21 = A`, `p0 = 0`, `p31 = 1`, tape cursor `1+i`, and integer memory `I` satisfying the shuffle invariant `FyInv t vs N S A I0 i I`. Then within `26K + 1` steps the machine is at `pc + 26` with cursor `1+n`, real memory unchanged, real registers other than 7 and 9 unchanged, pointers below 23 or above 36 unchanged, pointers 31 and 32 unchanged, and integer memory satisfying the invariant for `i = n`.
-- source:
--   Theorem 3.5, Lemma B.1 and Appendices B and C of "Node Differential Privacy via Node-Stable Graph Projections" (STOC 2027 submission 1257), pp. 12, 30-35, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1257.pdf

import Mathlib
import Definitions.hex_5a.hex_84.Def_NodeStableProj_Main_ReleaseProgWrap

open MeasureTheory SmaleNinth NodeStableProj.Release
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG NodeStableProj.ReleaseProgE
open NodeStableProj.ReleaseProg5

namespace NodeStableProj.Main

theorem prog_shuffle_spec {P : Program} {t : ℕ → unitInterval} {pc : ℕ} {M : ℤ → ℝ}
    (hP : At P pc (fyB pc)) (vs : List ℕ) (hnd : vs.Nodup) (n N : ℕ)
    (hn : vs.length = n) (hnN : n ≤ N) (S A : ℤ) (hS : 4 + (N : ℤ) ≤ S) (hA : S + n ≤ A)
    (I0 : ℤ → ℤ) (hv : ∀ j (h : j < vs.length), I0 (S + j) = vs[j]) (K : ℕ) :
    ∀ (i : ℕ) (R : ℕ → ℝ) (Pt : ℕ → ℤ) (I : ℤ → ℤ), i + K = n → Pt 23 = i → Pt 12 = n →
      Pt 18 = N → Pt 19 = S → Pt 21 = A → Pt 0 = 0 → Pt 31 = 1 →
      FyInv t vs N S A I0 i I →
      To P t (26 * K + 1) (mk pc R Pt M I (1 + i)) (fun st => ∃ R' Pt' I',
        st = mk (pc + 26) R' Pt' M I' (1 + n) ∧
        (∀ r, r ≠ 7 → r ≠ 9 → R' r = R r) ∧
        (∀ r, (r < 23 ∨ 36 < r) → Pt' r = Pt r) ∧ Pt' 31 = Pt 31 ∧ Pt' 32 = Pt 32 ∧
        FyInv t vs N S A I0 n I') := by sorry

end NodeStableProj.Main
