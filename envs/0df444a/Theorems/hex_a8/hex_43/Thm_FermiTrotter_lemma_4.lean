-- Prove2me | Theorems.hex_a8.hex_43.Thm_FermiTrotter_lemma_4
-- name    : FermiTrotter.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:42:40.106489+00:00
-- url     : https://prove2.me/theorems/a843c756-3409-559c-9083-b4312acf7835
-- title:
--   Lemma 4 — a fermionic path maps a basis state to $\pm$(basis state) or $0$
-- statement:
--   For every configuration $c$ of $n$ spin orbitals and every fermionic path $P=(-1)^a\cdots A_j^\dagger\cdots N_l\cdots A_k\cdots$, either $P|c\rangle=0$ or $P|c\rangle=\pm|c'\rangle$ for some configuration $c'$.
--
--   Differences from the source:
--   - encoding: fermionic path (−1)^a … A†_j … N_l … A_k … (110) → a sign exponent a ∈ Fin 2 and a list of letters (A†_j, A_k, N_l), first letter leftmost (Definitions FermiTrotter.Paths); reason: a word is exactly a finite sequence of letters
-- source:
--   Su, Huang, Campbell, Nearly tight Trotterization of interacting electrons, arXiv:2012.09194v2, Lemma 4 (p. 28)

import Mathlib
import Definitions.hex_13.hex_b8.Def_RealTsirelson_Fermion
import Definitions.hex_91.hex_87.Def_FermiTrotter_Basic
import Definitions.hex_ed.hex_23.Def_FermiTrotter_Paths

open scoped Matrix ComplexOrder InnerProductSpace

namespace FermiTrotter

/-- **Lemma 4** (p. 28). For every computational basis state `|c⟩` and every fermionic path
`P = (−1)^a ⋯ A†_j ⋯ N_l ⋯ A_k ⋯`, either `P|c⟩` is a computational basis state with a phase
`±1`, or `P|c⟩ = 0`. -/
theorem lemma_4 (n : ℕ) (P : Path n) (c : RealTsirelson.Fock n) :
    act P.eval (basisVec c) = 0 ∨
      ∃ (c' : RealTsirelson.Fock n) (s : ℂ), (s = 1 ∨ s = -1) ∧
        act P.eval (basisVec c) = s • basisVec c' := by sorry

end FermiTrotter
