-- Prove2me | Theorems.hex_62.hex_2f.Thm_BBAbelianDecomp_proposition_4_16
-- name    : BBAbelianDecomp.proposition_4_16
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:10.001082+00:00
-- url     : https://prove2.me/theorems/622fbb27-4dc8-566f-a0a8-3b0128666fb1
-- title:
--   Proposition 4.16 — high-order character bound $\ll h^de^{-4d^2}$ w.p. $1-O(N^{-15})$
-- statement:
--   Let $G$ be a finite Abelian group of order $N$, $K\le G$, and let $M\ge1$ be an integer fixed before sampling. Put $n=\lceil\log_2N\rceil$ and $d=\lceil\sqrt n\rceil+\lceil c\log n\rceil$ for a fixed $c>0$, and use the random-subset experiment with $X=\lceil n^{500\sqrt n}\rceil$. Then, for all sufficiently large $n$ depending only on $c$, with probability at least $1-O(N^{-15})$ over $\mathcal X$,
--   $$\sum_{\chi\in\mathcal A,\ \mathrm{ord}(\chi)\ge e^{10d}}\Big(\mathbb E_{g|\mathcal X}|F_\chi(h;g_1,\dots,g_d)|^2\Big)^{1/2}\ll h^de^{-4d^2}\tag{23}$$
--   holds simultaneously for all integers $h\ge e^{31d}$. The implied constant is absolute.
--
--   This controls the high-order term $E(h)$ in Theorem 4.7.
--
--   Differences from the source:
--   - encoding: O(·), Õ(·), 'sufficiently large n' → explicit constants ∃ C k n₀ chosen before n and G (after κ and C_enc where those occur); Õ(f) is ≤ C·f·(log₂ n)^k; reason: the standard reading of asymptotic bounds uniform in the group; a G-dependent constant would trivialise the statement
--   - reading: d = ⌈√n⌉ + ⌈c log n⌉ → log = log₂; reason: Section 2 fixes base-two logarithms; Theorem 4.7 writes ⌈c log₂ n⌉ for the same d
--   - encoding: O(N^{−15}) and ≪ with absolute implied constants → ∃ C₁ C₂ chosen before c, G, K, M; reason: absolute constants
-- source:
--   Luo, Li, Le Gall, Improved Quantum Algorithms for Black-Box Abelian Group Decomposition, arXiv:2609.36480v2, Proposition 4.16, p. 27 (PDF 27)

import Mathlib
import Definitions.hex_b7.hex_96.Def_BBAbelianDecomp_Character

namespace BBAbelianDecomp

/-- arXiv:2609.36480v2, Proposition 4.16, p. 27 (PDF 27), Equation (23). There are absolute
constants `C₁, C₂` such that for every `c > 0` and all sufficiently large `n` (depending only on `c`):
for every finite Abelian group `G` of order `N` with `n = ⌈log₂ N⌉`, `d = ⌈√n⌉ + ⌈c log₂ n⌉`, every
`K ≤ G` and every integer `M ≥ 1`, with probability at least `1 − C₁ N^{−15}` over the uniformly random
`X`-subset `𝒳`, simultaneously for all integers `h ≥ e^{31d}`,
`Σ_{χ ∈ 𝒜, ord(χ) ≥ e^{10d}} (E_{g|𝒳} |F_χ(h; g_1, …, g_d)|²)^{1/2} ≤ C₂ h^d e^{−4d²}`. -/
theorem proposition_4_16 : ∃ C₁ C₂ : ℝ, ∀ c : ℝ, 0 < c → ∃ n₀ : ℕ,
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
    n₀ ≤ Nat.clog 2 (Fintype.card G) → ∀ (K : AddSubgroup G) (M : ℕ), 1 ≤ M →
    1 - C₁ * (Fintype.card G : ℝ) ^ (-15 : ℤ) ≤
      probSubset (Xparam (Nat.clog 2 (Fintype.card G))) (fun 𝒳 => ∀ h : ℕ,
        Real.exp (31 * (dParam (Nat.clog 2 (Fintype.card G)) c : ℝ)) ≤ h →
        ∑ᶠ χ ∈ {χ : AddChar G ℂ | χ ∈ charA M K ∧
            Real.exp (10 * (dParam (Nat.clog 2 (Fintype.card G)) c : ℝ)) ≤ (orderOf χ : ℝ)},
          Real.sqrt (condExp (dParam (Nat.clog 2 (Fintype.card G)) c) 𝒳
            (fun g => ((‖Fchi χ h g (Fin.elim0 : Fin 0 → G)‖ ^ 2 : ℝ) : ℂ))).re ≤
        C₂ * (h : ℝ) ^ (dParam (Nat.clog 2 (Fintype.card G)) c) *
          Real.exp (-4 * (dParam (Nat.clog 2 (Fintype.card G)) c : ℝ) ^ 2)) := by sorry

end BBAbelianDecomp
