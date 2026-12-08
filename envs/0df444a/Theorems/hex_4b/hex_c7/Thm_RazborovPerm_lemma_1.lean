-- Prove2me | Theorems.hex_4b.hex_c7.Thm_RazborovPerm_lemma_1
-- name    : RazborovPerm.lemma_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:25.841841+00:00
-- url     : https://prove2.me/theorems/4bc7027d-30f6-5eb7-bfdf-386c7a33e822
-- title:
--   Lemma 1 — $\mathfrak M_m$ is a regular lattice with meet $\ulcorner\mathfrak U_1\cap\mathfrak U_2\urcorner$ and join $\ulcorner\overline{\mathfrak U_3}\urcorner$ (corrected: part a) for $m\ge256$)
-- statement:
--   a) For every $m\ge256$, $\mathfrak M_m$ is a regular lattice.
--
--   b) For every $m\ge1$ and all closed $\mathfrak U_1,\mathfrak U_2\subseteq\mathfrak U$, the lattice operations of $\mathfrak M_m$ satisfy $\ulcorner\mathfrak U_1\urcorner\sqcap\ulcorner\mathfrak U_2\urcorner=\ulcorner\mathfrak U_1\cap\mathfrak U_2\urcorner$ and $\ulcorner\mathfrak U_1\urcorner\sqcup\ulcorner\mathfrak U_2\urcorner=\ulcorner\overline{\mathfrak U_3}\urcorner$, where $\mathfrak U_3=\mathfrak U_1\cup\mathfrak U_2$: the right-hand sides are the greatest lower bound and the least upper bound of $\ulcorner\mathfrak U_1\urcorner,\ulcorner\mathfrak U_2\urcorner$ in $\mathfrak M_m$.
--
--   Differences from the source:
--   - correction: a) 𝔐_m is a regular lattice (every m) → a) for m ≥ 256; reason: for 1 ≤ m ≤ 255, s = [log₂m/8] = 0, so 𝔘 = {∅} and every member of 𝔐_m is ∅ or B_n, while A(x_11) = ⌜{e_11}⌝ is neither; counterexample m = 2: s = 0, r = 1, 𝔐_2 = {∅, B_4} ∌ A(x_11). The proof's A(x_ij) = ⌜{e_ij}⌝ needs {e_ij} ∈ 𝔘, i.e. s ≥ 1, which holds exactly for m ≥ 256 (then also r ≥ 2, so ∅ and {E ∈ 𝔘 | e_ij ∈ E} are closed)
--   - encoding: the equations ⌜𝔘1⌝ ⊓ ⌜𝔘2⌝ = ⌜𝔘1 ∩ 𝔘2⌝, ⌜𝔘1⌝ ⊔ ⌜𝔘2⌝ = ⌜𝔘̄3⌝ → ⌜𝔘1 ∩ 𝔘2⌝ is the greatest lower bound and ⌜𝔘̄3⌝ the least upper bound of ⌜𝔘1⌝, ⌜𝔘2⌝ in 𝔐_m; reason: a meet or join in a poset is unique, so the two forms say the same
--   - encoding: m the size of an m × m matrix → b) for m ≥ 1; reason: log₂ m in (20)–(21) is defined for m ≥ 1
-- source:
--   Razborov, Math. Notes 37 (1985), Lemma 1, p. 488

import Mathlib
import Definitions.hex_5f.hex_71.Def_RazborovPerm_RegularLattice
import Definitions.hex_41.hex_94.Def_RazborovPerm_Permanent

set_option autoImplicit false

namespace RazborovPerm

/-- Lemma 1 (Razborov, Math. Notes 37 (1985), p. 488), corrected in part a).

a) For `m ≥ 256` (so that `s ≥ 1`), `𝔐ₘ` is a regular lattice.
b) For every `m ≥ 1` and closed `𝔘₁, 𝔘₂ ⊆ 𝔘`, `⌜𝔘₁ ∩ 𝔘₂⌝` is the meet and `⌜closure(𝔘₁ ∪ 𝔘₂)⌝` the
join of `⌜𝔘₁⌝` and `⌜𝔘₂⌝` in `𝔐ₘ`: `⌜𝔘₁⌝ ⊓ ⌜𝔘₂⌝ = ⌜𝔘₁ ∩ 𝔘₂⌝`, `⌜𝔘₁⌝ ⊔ ⌜𝔘₂⌝ = ⌜𝔘̄₃⌝`,
`𝔘₃ = 𝔘₁ ∪ 𝔘₂`. -/
theorem lemma_1 :
    (∀ m : ℕ, 256 ≤ m → IsRegularLattice (frakM m)) ∧
      (∀ m : ℕ, 1 ≤ m → ∀ U₁ U₂ : Set (Finset (Fin m × Fin m)),
        IsClosedFamily m U₁ → IsClosedFamily m U₂ →
          IsMeetIn (frakM m) (upperClosure U₁) (upperClosure U₂) (upperClosure (U₁ ∩ U₂)) ∧
          IsJoinIn (frakM m) (upperClosure U₁) (upperClosure U₂)
            (upperClosure (closure m (U₁ ∪ U₂)))) := by sorry

end RazborovPerm
