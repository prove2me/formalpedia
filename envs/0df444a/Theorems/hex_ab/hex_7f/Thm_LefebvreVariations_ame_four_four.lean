-- Prove2me | Theorems.hex_ab.hex_7f.Thm_LefebvreVariations_ame_four_four
-- name    : LefebvreVariations.ame_four_four
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:18:41.947703+00:00
-- url     : https://prove2.me/theorems/ab7f07bc-3d47-54b2-a0ad-d587c5b56041
-- title:
--   Lefebvre's variations, No. 293 — on a theme by Open Quantum Problem 35: an absolutely maximally entangled state of four ququarts exists
-- statement:
--   There is a unit vector $\psi\in(\mathbb{C}^{4})^{\otimes 4}$ that is **absolutely maximally entangled**: for every permutation $\pi$ of the 4 tensor factors, the reduced density matrix of $\pi\psi$ on its first 2 factors is maximally mixed,
--   $$
--   \operatorname{Tr}_{3,\dots,4}\,|\pi\psi\rangle\langle\pi\psi| \;=\; 4^{-2}\,\mathbb{1}_{16}.
--   $$
--   In other words, $\mathrm{AME}(4,4)$ exists: four ququarts can be arranged so that every set of 2 of them is maximally entangled with the rest.
--
--   This is the case $n=4$, $d=4$ of the question for which $(n,d)$ an $\mathrm{AME}(n,d)$ state exists, the question behind the mission target $\mathrm{AME}(12,5)$. The state is the equal superposition of the 16 words of a [4,2,3] MDS code over the field F_4 (any two codewords agreeing on two coordinates coincide).
--
--   **Formalization Note** The statement is `ExistsAME 4 4` in the platform definitions `Def_AME125_Defs`: `ExistsAME n d` asks for a vector `ψ : EuclideanSpace ℂ (Fin n → Fin d)` of norm $1$ such that for every `π : Equiv.Perm (Fin n)` the reduced density matrix on the first `n / 2` factors of `permuteState π ψ` equals `maximallyMixed (n/2) d`, that is $d^{-n/2}$ times the identity. Here `n / 2 = 2` and `d = 4`.
--
--   **Why this is a variation.** Variation on the open Open Quantum Problem 35 (existence of absolutely maximally entangled AME(n,d) states, mission target AME(12,5)). It is the case n = 4, d = 4, stated with the parent's own definitions (ExistsAME); a finite explicit state with a finite check over the 4! permutations, complementing the cases (4,3) and (5,2).
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   Existence: A. J. Scott, Phys. Rev. A 69 (2004) 052330 (AME(4,d) for all d>=3 prime power, via MDS codes); Higuchi-Sudbery, Phys. Lett. A 273 (2000) 213 (cited from memory). Origin of this statement: the case n = 4, d = 4 of Open Quantum Problem 35 of the IQOQI Vienna list, formalized in the platform theorem family OpenQuantumProblem35. Truth check: the author verified the construction by computer (rank over the base field of every adjacency block of the graph state for all bipartitions); any two codewords of the [4,2,3] MDS code over F_4 differing nowhere on two coordinates coincide, so every two-party reduction of the uniform superposition is 1/16 times the identity.

import Mathlib
import Definitions.hex_86.hex_2a.Def_AME125_Defs

set_option autoImplicit false

namespace LefebvreVariations

open OpenQuantumProblem35

/-- **An absolutely maximally entangled state of four ququarts.** `ExistsAME 4 4` holds: there is a unit
vector of `(ℂ^4)^{⊗4}` all of whose `2`-party reductions (for every choice of the parties kept, in
every order) are maximally mixed. It is the `n = 4`, `d = 4` instance of the problem of which
`AME(n, d)` exist (Open Quantum Problem 35 of the IQOQI Vienna list, whose mission target is the
`n = 12`, `d = 5` case). The state is the equal superposition of the sixteen words of the `[4, 2, 3]` MDS code (the extended Reed–Solomon code) over the field with four elements (Scott, Phys. Rev. A 69 (2004) 052330; Higuchi–Sudbery 2000, cited from memory).

**Formalization Note.** `ExistsAME`, `IsAME` and the other notions are the platform definitions
`Def_AME125_Defs` in namespace `OpenQuantumProblem35`. -/
theorem ame_four_four : ExistsAME 4 4 := by
  sorry

end LefebvreVariations
