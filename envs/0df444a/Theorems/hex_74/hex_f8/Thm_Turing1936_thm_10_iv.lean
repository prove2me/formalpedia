-- Prove2me | Theorems.hex_74.hex_f8.Thm_Turing1936_thm_10_iv
-- name    : Turing1936.thm_10_iv
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:36.095217+00:00
-- url     : https://prove2.me/theorems/74f8936b-7f46-5d6f-8178-5c363944dd6f
-- title:
--   §10 theorem (iv) — a 0/1-valued computable function is a computable sequence
-- statement:
--   If $\varphi(n)$ is a computable function whose value is always $0$ or $1$, then the sequence whose $n$-th figure is $\varphi(n)$ ($n=1,2,\dots$) is computable.
--
--   Differences from the source:
--   - encoding: the n-th figure is φ(n), n = 1, 2, … → Lean figure k is φ(k + 1); reason: sequences are indexed from their first figure, computable functions from 0; any fixed shift is a convention
--   - reading: γ(α, n): the number of 1s between the n-th and (n+1)-th 0 of α, for n an integer → gammaFn, n = 0, 1, 2, …, the '0-th 0' being the start of α; reason: the paper does not say where n starts; with this convention every φ : ℕ → ℕ arises
--   - reading: a-machine of §§1–2 (tape, scanned square, table; 'prints') → table in standard form (N1)–(N3) as a list of lines qᵢSⱼSₖXqₘ (at most one per (qᵢ,Sⱼ)), tape squares indexed by ℕ, start on square 0 in q₁, a missing line or a left move on square 0 is no possible move, a line prints Sₖ only when Sₖ ≠ Sⱼ; reason: §5 puts every table in this form and writes 'no printing' as PSⱼ; §11 numbers the squares u, u′, u″, … from the start square; the paper never fixes the tape's left end
-- source:
--   Turing, Proc. London Math. Soc. (2) 42, §10 theorem (iv), p. 255

import Mathlib
import Definitions.hex_47.hex_d7.Def_Turing1936_Defines

/-!
# Turing (1936/37): `Turing1936.thm_10_iv`

A. M. Turing, *On computable numbers, with an application to the Entscheidungsproblem*,
Proc. London Math. Soc. (2) 42 (1937) 230–265; *A Correction*, (2) 43 (1937) 544–546.
-/

namespace Turing1936

/-- §10 theorem (iv) (p. 255): if `φ(n)` is a computable function whose value is always `0` or
`1`, then the sequence whose `n`-th figure is `φ(n)` is computable. (Lean index `k` is the
figure `n = k + 1`.) -/
theorem thm_10_iv (φ : ℕ → ℕ) (hφ : CompFn φ) (h01 : ∀ n, φ n = 0 ∨ φ n = 1) :
    ComputableSeq (fun k : ℕ => decide (φ (k + 1) = 1)) := by sorry

end Turing1936
