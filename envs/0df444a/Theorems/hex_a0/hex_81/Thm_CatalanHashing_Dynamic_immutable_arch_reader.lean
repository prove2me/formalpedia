-- Prove2me | Theorems.hex_a0.hex_81.Thm_CatalanHashing_Dynamic_immutable_arch_reader
-- name    : CatalanHashing.Dynamic.immutable_arch_reader
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T14:53:47.679982+00:00
-- url     : https://prove2.me/theorems/a081bce7-04af-51c5-844a-78d4d6d6133a
-- title:
--   An immutable ARCH snapshot answers from the physical prefix by its ARCH deadline
-- statement:
--   Suppose a resident snapshot of total item length strictly below $m$ is stored on an $m$-cell cycle. A finite batch of hash requests constructs its packed immutable ARCH image, with six metadata bits per word. For every oracle outcome, key, and prefix of $n\le m$ words from its home, every completed answer of the physical reader equals the snapshot lookup. The reader has completed as soon as the prefix reaches the abstract ARCH query cost, and in particular after one full cycle.
-- source:
--   Conway, Komlós and Kuszmaul, Catalan Hashing: Efficient Linear Probing for Variable-Length Items, §§3, 7.2, 8.2 and Appendix A, https://arxiv.org/html/2611.05235v1 .

import Definitions.hex_4d.hex_58.Def_CatalanHashing_Dynamic_StaticReader

namespace CatalanHashing.Dynamic
open WindowRouting WindowCharges WindowKernels StaticReader

theorem immutable_arch_reader {m w : ℕ} [NeZero m] (s : LiveSet w)
    (room : (∑ x : keys s, residentLength s x) < m) :
    ∃ build : Draw w (Memory m w 6), ∀ ω : Omega w,
      let c := fun x : keys s => canonical m (ω (0,x.val))
      let occ := arch m (residentLength s) (fun x => ω (0,x.val))
      build.eval ω = render s c occ ∧ ∀ k : Key w, ∀ n ≤ m,
        let t := canonical m (ω (0,k))
        let out := (StaticReader.inspect t k ((List.range n).map fun d => build.eval ω (shift t d))).eval ω
        (∀ a, out = some a → a = s.lookup k) ∧ (archScan m s k ω ≤ n ∨ m ≤ n → out.isSome) := by sorry
end CatalanHashing.Dynamic
