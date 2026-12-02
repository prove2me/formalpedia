-- Prove2me | Theorems.hex_87.hex_c4.Thm_AnholcerEtAl2026_many_maximal_drafts
-- name    : AnholcerEtAl2026.many_maximal_drafts
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T13:27:27.069442+00:00
-- url     : https://prove2.me/theorems/87c4a4e1-457b-54f2-abc3-358ada7cdc1f
-- title:
--   Proposition 4.3: many maximal drafts
-- statement:
--   For a permutation $f$ of the agents with $f^{-1}(a)\le a+1$ for all $a$, the word $f(0)\cdots f(n-1)$ followed by $n-1\cdots 0$ is universal for $K_n$; there are $2^{n-1}$ such $f$; their relabellings give exactly $n!\,2^{n-1}$ distinct words; and all of them are universal.
-- source:
--   M. Anholcer, M. Bartkowiak, B. Bosek, J. Grytczuk, How long can a draft be fair? Picking orders that guarantee EFX for every Borda profile, arXiv:2611.41596v1 (2026), Proposition 4.3

import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Mathlib

namespace AnholcerEtAl2026
open Finset

theorem many_maximal_drafts (n : ℕ) (hn : 1 ≤ n) :
    (∀ f : Equiv.Perm (Fin n), (∀ a, (f.symm a : ℕ) ≤ a + 1) →
      Universal ⊤ (List.ofFn (fun p : Fin n => f p) ++ List.ofFn (fun k : Fin n => Fin.rev k))) ∧
    Nat.card {f : Equiv.Perm (Fin n) // ∀ a, (f.symm a : ℕ) ≤ a + 1} = 2 ^ (n - 1) ∧
    Nat.card {w : List (Fin n) // ∃ π : Equiv.Perm (Fin n), ∃ f : Equiv.Perm (Fin n),
        (∀ a, (f.symm a : ℕ) ≤ a + 1) ∧
        w = (List.ofFn (fun p : Fin n => f p) ++ List.ofFn (fun k : Fin n => Fin.rev k)).map π} =
      n.factorial * 2 ^ (n - 1) ∧
    ∀ π f : Equiv.Perm (Fin n), (∀ a, (f.symm a : ℕ) ≤ a + 1) →
      Universal ⊤ ((List.ofFn (fun p : Fin n => f p) ++ List.ofFn (fun k : Fin n => Fin.rev k)).map π) := by sorry

end AnholcerEtAl2026
