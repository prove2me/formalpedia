-- Prove2me | Theorems.hex_9d.hex_a9.Thm_NatInvMeasMWU_corollary_5_4
-- name    : NatInvMeasMWU.corollary_5_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:05.574822+00:00
-- url     : https://prove2.me/theorems/9da98324-5c1e-5bb4-b0aa-56a71d2d0a8e
-- title:
--   Corollary 5.4 — for b = k/n and large a, an attracting periodic orbit attracts Lebesgue-a.e. point and time averages converge to the orbit average
-- statement:
--   Let $b=k/n$ with $k,n$ coprime natural numbers, $0<k<n$. There is $a_0$ such that for every $a>a_0$ the MWU map $f_{MW}$ on $[0,1]$ has an attracting periodic orbit (through some $z$, of some period $p>0$) attracting the trajectories of Lebesgue-almost every $x\in[0,1]$, and for every continuous $O:[0,1]\to\mathbb R$ and Lebesgue-almost every $x$, the time averages $\hat O(f_{MW}^i(x))$ exist for all $i$, $\hat O$ exists and takes one value $L$ at every point of the orbit, and $\lim_i\hat O(f_{MW}^i(x))=L$.
--
--   Differences from the source:
--   - reading: "Let O be continuous … If the parameter a is large enough, then there exists an attracting periodic orbit …; moreover, for almost all x …" → ∃ a₀, ∀ a > a₀, ∃ orbit attracting a.e. point, and for every continuous O the time-average conclusion; reason: the orbit claim does not involve O, and the time-average claim then holds for every continuous O by Proposition 4.3, so choosing a₀ before O is the same statement
--   - encoding: k, n coprime natural numbers with k < n → 0 < k < n and Nat.Coprime k n; reason: k = 0 would force n = 1 and b = 0, outside the model domain b ∈ (0,1) of Section 5.1
--   - reading: lim Ô(f^i x) = Ô(z), Ô defined when the limit exists → explicit existence of every time average involved, with a common value L on the orbit; reason: avoids a junk limit value
--   - encoding: Borel measures on [0,1] and Lebesgue measure on [0,1] → measures on the subtype unitInterval = Icc 0 1, with volume the restricted Lebesgue measure; reason: same σ-algebra and same measures; f_MW is the restriction fMWI of the real formula, which maps [0,1] into itself
-- source:
--   arXiv:2607.21805v1, Corollary 5.4, p. 9 (PDF 10)

import Mathlib
import Definitions.hex_2a.hex_44.Def_NatInvMeasMWU_Basic
import Definitions.hex_d1.hex_ef.Def_NatInvMeasMWU_MWU

set_option autoImplicit false

open Filter Topology MeasureTheory

namespace NatInvMeasMWU

/-- **Corollary 5.4** (arXiv:2607.21805v1, p. 9 (PDF 10)). Let `b = k/n` with `k, n` coprime
natural numbers, `0 < k < n`. There is a threshold `a₀` such that for every `a > a₀` the MWU map
`f_MW` on `[0,1]` has an attracting periodic orbit (through a point `z`, of some period `p > 0`)
that attracts the trajectories of Lebesgue-almost every point of `[0,1]`, and moreover for every
continuous observable `O : [0,1] → ℝ` and Lebesgue-almost every `x ∈ [0,1]`, the time averages
`Ô(f_MW^i(x))` exist for all `i`, the time average `Ô(z')` exists and takes the same value `L` at
every point `z'` of the orbit, and `lim_{i→∞} Ô(f_MW^i(x)) = L`. -/
theorem corollary_5_4 (k n : ℕ) (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n) :
    ∃ a₀ : ℝ, ∀ a : ℝ, a₀ < a → ∃ p : ℕ, ∃ z : unitInterval,
      IsAttractingPeriodicPt (fMWI a ((k : ℝ) / n)) p z ∧
      (∀ᵐ x ∂(volume : Measure unitInterval), AttractedTo (fMWI a ((k : ℝ) / n)) p z x) ∧
      ∀ O : unitInterval → ℝ, Continuous O →
        ∀ᵐ x ∂(volume : Measure unitInterval), ∃ L : ℝ,
          (∀ j < p, HasTimeAvg (fMWI a ((k : ℝ) / n)) O ((fMWI a ((k : ℝ) / n))^[j] z) L) ∧
          ∃ g : ℕ → ℝ,
            (∀ i, HasTimeAvg (fMWI a ((k : ℝ) / n)) O ((fMWI a ((k : ℝ) / n))^[i] x) (g i)) ∧
            Tendsto g atTop (𝓝 L) := by sorry

end NatInvMeasMWU
