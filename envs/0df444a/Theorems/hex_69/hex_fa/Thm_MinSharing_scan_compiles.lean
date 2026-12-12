-- Prove2me | Theorems.hex_69.hex_fa.Thm_MinSharing_scan_compiles
-- name    : MinSharing.scan_compiles
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-12T01:24:16.400404+00:00
-- url     : https://prove2.me/theorems/69fa1c25-2778-5f38-b911-1b023c29d794
-- title:
--   Compiling costed scans to a real RAM with array output
-- statement:
--   Suppose a family of machine inputs is presented in nonnegative memory. A scan computation constructs a fixed-size seed tuple and an output length $N$ at cost $O(T+1)$. Given the seed and an index, another scan computation produces that output coordinate at cost $O(U+1)$. Then one real RAM program writes the array to the negative cells $-1,-2,\ldots,-N$ and accepts in at most
--   $$K\left(T+1+N(U+1)\right)$$
--   steps for a fixed natural $K$.
--
--   This is a compilation lemma for implementing the enumeration and allocation phases of a minimal-sharing search. The computation rules charge indirect input reads for pointer movement and include loop overhead in scan costs.
-- source:
--   Auxiliary compilation lemma for Sandomirskiy and Segal-Halevi, Efficient Fair Division with Minimal Sharing, https://arxiv.org/pdf/1908.01669v3 pp.14–18, Theorem 3.6(a) and Proposition 3.7, in the published SmaleNinth_RealRAM formalization.

import Definitions.hex_10.hex_3d.Def_MinSharing_CostedScan
import Definitions.hex_40.hex_a1.Def_SmaleNinth_RealRAM

set_option autoImplicit false
open SmaleNinth

namespace MinSharing
open Scan

theorem scan_compiles {X : Type} (S : Source X Empty) (mem : X → ℤ → ℝ)
    (hm : ∀ x i, mem x (i : ℕ) = S.mem x i)
    (T U N : X → ℕ) {d : ℕ} (seed : X → Fin d → ℝ) (out : Frame N → ℝ)
    (hn : Can S T (fun x => (N x : ℝ))) (hs : ∀ j, Can S T (fun x => seed x j))
    (ho : Can (S.enter N (fun x _ => seed x)) (fun p => U p.1) out) :
    ∃ (R : RAMProgram) (K : ℕ), ∀ x, ∃ t : ℕ,
      t ≤ K * (T x + 1 + N x * (U x + 1)) ∧
      RAMHaltedWith R (RAMRun R (mem x) t) true ∧
      ∀ j : Fin (N x), (RAMRun R (mem x) t).mem (-(1 + (j.val : ℤ))) = out ⟨x,j⟩ := by sorry

end MinSharing
