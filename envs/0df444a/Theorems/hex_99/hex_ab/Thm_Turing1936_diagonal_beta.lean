-- Prove2me | Theorems.hex_99.hex_ab.Thm_Turing1936_diagonal_beta
-- name    : Turing1936.diagonal_beta
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:22:54.568478+00:00
-- url     : https://prove2.me/theorems/99abccb7-5051-504b-b80b-150e0a1fb614
-- title:
--   The diagonal sequence β (§8) — the sequence with n-th figure 1 − φₙ(n) is not computable
-- statement:
--   Let $\alpha_n$ be the sequence computed by the machine whose D.N is the $n$-th satisfactory number, and $\varphi_n(m)$ its $m$-th figure. The sequence $\beta$ whose $n$-th figure is $1-\varphi_n(n)$ is not computable.
--
--   Differences from the source:
--   - reading: a-machine of §§1–2 (tape, scanned square, table; 'prints') → table in standard form (N1)–(N3) as a list of lines qᵢSⱼSₖXqₘ (at most one per (qᵢ,Sⱼ)), tape squares indexed by ℕ, start on square 0 in q₁, a missing line or a left move on square 0 is no possible move, a line prints Sₖ only when Sₖ ≠ Sⱼ; reason: §5 puts every table in this form and writes 'no printing' as PSⱼ; §11 numbers the squares u, u′, u″, … from the start square; the paper never fixes the tape's left end
--   - reading: 'let αₙ be the n-th computable sequence' → αₙ = the sequence of M(the n-th satisfactory number); reason: this is the enumeration the machine ℋ of §8 uses (R(N)-th figure of M(N) for satisfactory N)
--   - encoding: n-th figure of a sequence, n = 1, 2, … → Lean index k = n − 1 of a sequence ℕ → Bool (true is the figure 1); reason: index shift only
-- source:
--   Turing, Proc. London Math. Soc. (2) 42, The diagonal sequence β is not computable (§8), p. 246

import Mathlib
import Definitions.hex_96.hex_cd.Def_Turing1936_Machine

/-!
# Turing (1936/37): `Turing1936.diagonal_beta`

A. M. Turing, *On computable numbers, with an application to the Entscheidungsproblem*,
Proc. London Math. Soc. (2) 42 (1937) 230–265; *A Correction*, (2) 43 (1937) 544–546.
-/

namespace Turing1936

/-- The diagonal sequence `β` is not computable (§8, p. 246). Let `αₙ` be the sequence computed by
the machine whose D.N is the `n`-th satisfactory number and `φₙ(m)` its `m`-th figure; the
sequence `β` whose `n`-th figure is `1 − φₙ(n)` is not computable. (Lean index `k` is the
`(k+1)`-th figure / satisfactory number.) -/
theorem diagonal_beta :
    ¬ ComputableSeq (fun k : ℕ => !(dnSeq (Nat.nth Satisfactory k) k)) := by sorry

end Turing1936
