-- Prove2me | Theorems.hex_96.hex_54.Thm_SampMinEnt_lemma_7_2
-- name    : SampMinEnt.lemma_7_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:15:14.217949+00:00
-- url     : https://prove2.me/theorems/96542bab-8f8a-5b3f-a928-07ec209340bc
-- title:
--   Lemma 7.2 (corrected: integrality $L=Q^{4^f}$, $r\mid Q^{3^f}$; strict bit bound for $f\ge1$, $L\ge2$), p. 43 — ReSamp
-- statement:
--   Let $r\ge1$, $L=Q^{4^f}$ with $r\mid Q^{3^f}$ (when $f\ge1$) and $L^{(3/4)^f}=Q^{3^f}\ge r^4$, and $\rho_{ZE}$ a state classical on the $L$-bit string $Z$. With $f$ independent uniform $r$-subset seeds $S$ and $Z'=\mathrm{ReSamp}(Z,f,r,S)$: $Z'$ is an $L^{(3/4)^f}$-bit substring of $Z$ (its bits are those of $Z$ at strictly increasing positions); for every $\varepsilon\ge0$
--   $$R^{\varepsilon+\gamma}_{\min}(Z'|ES)_\rho\ge R^\varepsilon_{\min}(Z|ES)_\rho-\frac{5f\log r}{r^{1/4}},\qquad\gamma=5f\cdot2^{-\sqrt r/8}\quad(65);$$
--   and the seed length $\sum_{i=1}^f\lceil\log\binom{n^{(i)}}r\rceil$ is at most $fr\log L$, and less than $fr\log L$ when $f\ge1$ and $L\ge2$.
--
--   Logarithms are binary.
--
--   Differences from the source:
--   - correction: ReSamp on any L-bit string with L^{(3/4)^f} ≥ r^4 → L = Q^{4^f} and, for f ≥ 1, r ∣ Q^{3^f}; reason: each round of Samp needs a fourth-power length L^{(i)} with r ∣ L^{(i)3/4} (as in Lemma 7.1); these hold for all rounds exactly when L = Q^{4^f} and r ∣ Q^{3^f}. Excluded: all other L
--   - correction: 'consumes less than fr log L independent random bits' → ≤ for all f, L; < when f ≥ 1 and L ≥ 2; reason: at f = 0 both sides are 0, and at L = 1 both are 0. Excluded from the strict clause: f = 0 or L = 1
--   - reading: 'Z′ is a L^{(3/4)^f}-bit substring of Z' → for seeds of size r, Z′_k = Z_{p(k)} for a strictly increasing p : Fin Q^{3^f} → Fin L; reason: the output concatenates chosen blocks in increasing order
--   - reading: S independent random bits → f independent uniform r-subsets (S^{(1)}, …, S^{(f)}); reason: Figures 10-11 identify the random bits with the subsets
--   - encoding: ε the smoothing parameter of (65) → hypothesis ε ≥ 0; reason: smooth entropies are defined for ε ≥ 0
--   - encoding: the rider 'In particular, if L = 2^r, then approximately f ≈ …' → not formalized; reason: an approximate statement without constants ('≈', '≲', 'for large r'); listed as not planned in the source map
--   - encoding: entropies in ℝ ∪ {+∞} with +∞ for the zero operator (p. 17) → EReal values, never ⊥; reason: Lean convention; same instances
-- source:
--   R. König, R. Renner, Sampling of min-entropy relative to quantum knowledge, arXiv:0712.4291v1, Lemma 7.2, p. 43 (PDF 43)

import Mathlib
import Definitions.hex_8a.hex_0f.Def_SampMinEnt_Operators
import Definitions.hex_cf.hex_80.Def_SampMinEnt_Entropy
import Definitions.hex_13.hex_b8.Def_SampMinEnt_Samp

open Matrix
open scoped ComplexOrder

/-!
König, Renner, arXiv:0712.4291v1, Lemma 7.2, p. 43: "Let ρ_ZE be such that Z is an L-bit string.
Let f and L be such that L^{(3/4)^f} ≥ r^4. Let S be independent random bits and let
Z′ = ReSamp(Z, f, r, S). Then Z′ is a L^{(3/4)^f}-bit substring of Z, with
R^{ε+γ}_min(Z′|ES)_ρ ≥ R^ε_min(Z|ES)_ρ − 5f log r/r^{1/4} (65) where γ = 5f·2^{−√r/8}. The generation
of Z′ consumes less than fr log L independent random bits from S."
Not formalized: the rider "In particular, if L = 2^r, then approximately f ≈ … (for large r) …".
Integrality: every round needs a fourth-power length and `r ∣ L^{(i)3/4}`; this holds exactly when
`L = Q^{4^f}` and (for `f ≥ 1`) `r ∣ Q^{3^f}`; then `L^{(i)} = Q^{4^{f−i}3^i}` and
`L^{(3/4)^f} = Q^{3^f}`. The seed is `f` independent uniform `r`-subsets; round `i` uses
`⌈log binom(n^{(i)}, r)⌉` bits. "Substring": the output bits are the bits of `Z` at strictly
increasing positions.
-/

namespace SampMinEnt

/-- Lemma 7.2: `f` rounds of `Samp` (`ReSamp`). -/
theorem lemma_7_2 {E : Type} [Fintype E] [DecidableEq E] (r Q f L : ℕ) (hr : 1 ≤ r)
    (hL : L = Q ^ (4 ^ f)) (hdiv : 0 < f → r ∣ Q ^ (3 ^ f)) (hrL : r ^ 4 ≤ Q ^ (3 ^ f))
    (ρ : Matrix ((Fin L → Bool) × E) ((Fin L → Bool) × E) ℂ) (hρ : IsDensity ρ)
    (hcl : IsClassicalOn ρ) :
    -- `Z′` is a `Q^{3^f} = L^{(3/4)^f}`-bit substring of `Z`
    (∀ S : ResSeed Q f r, (∀ i, (S i).card = r) →
      ∃ p : Fin (Q ^ (3 ^ f)) → Fin L, StrictMono p ∧ ∀ z : Fin L → Bool, ∀ k, reSamp Q f r z S k = z (p k)) ∧
    -- (65)
    (∀ ε : ℝ, 0 ≤ ε →
      Rmin ε (withSeed (resSeedDist Q f r) ρ) -
          ((5 * f * Real.logb 2 r / (r : ℝ) ^ ((1 : ℝ) / 4) : ℝ) : EReal) ≤
        Rmin (ε + 5 * f * (2 : ℝ) ^ (-(Real.sqrt r / 8)))
          (seededOutput (fun z S => reSamp Q f r z S) (resSeedDist Q f r) ρ)) ∧
    -- seed length
    ((∑ i ∈ Finset.range f, (⌈Real.logb 2 (Nat.choose (resBlocks Q f r i) r)⌉₊ : ℝ)) ≤
      f * r * Real.logb 2 L) ∧
    (1 ≤ f → 2 ≤ L →
      (∑ i ∈ Finset.range f, (⌈Real.logb 2 (Nat.choose (resBlocks Q f r i) r)⌉₊ : ℝ)) <
        f * r * Real.logb 2 L) := by sorry

end SampMinEnt
