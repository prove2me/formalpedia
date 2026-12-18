-- Prove2me | Theorems.hex_d8.hex_2e.Thm_GeneralQPA_corollary_S4_23
-- name    : GeneralQPA.corollary_S4_23
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:46.314567+00:00
-- url     : https://prove2.me/theorems/d82eaf38-bb83-5386-8aa0-276ab0523054
-- title:
--   Corollary S4.23 — extensive deviations from overhang removal are exponentially suppressed
-- statement:
--   In the setting of Lemma S4.22, assume the admissible extensive rates $0\le R^\infty_\ell\le\delta^\infty_{\ell,\ell+1}$ for $\ell=k,\dots,d$, where $\delta^\infty_{\ell,\ell+1}=\delta^\infty_{k,\ell+1}-\delta^\infty_{k,\ell}$ ($\delta^\infty_{k,k}=0$, $\delta^\infty_{d,d+1}=\infty$). Then $I_n(t)\le e^{n\Phi+o(n)}$, the rate satisfies $\Phi\le0$, and $\Phi=0$ if and only if the rates are those of the saturated asymptotic overhang removal rule: with $i^*=\min\{i\mid\delta^\infty_{k,i+1}>R^\infty\}$,
--
--   $$R^\infty_\ell=0\ (\ell<k),\quad \delta^\infty_{\ell,\ell+1}\ (k\le\ell<i^*),\quad R^\infty-\delta^\infty_{k,i^*}\ (\ell=i^*),\quad 0\ (\ell>i^*).$$
--
--   Consequently every extensive deviation from overhang removal has $\Phi<0$ and is exponentially suppressed.
--
--   Differences from the source:
--   - reading: the setting of Lemma S4.22 → sectors [ς_n] ⊢_d n with valid removal vectors, as in Lemma S4.22; reason: see Lemma S4.22
--   - encoding: δ^∞_{k,ℓ} for ℓ ≥ k with δ^∞_{k,k} = 0 → a vector δ with δ_k = 0 (entries ℓ < k unused); the saturated rule is overhangRates for the row vector x_ℓ = −δ_ℓ (ℓ ≥ k), 0 (ℓ < k); reason: x_k − x_{i+1} = δ^∞_{k,i+1} and x_i − x_{i+1} = δ^∞_{i,i+1}, so overhangRates is Eq. (S205)
--   - encoding: o(n) terms → as in Lemma S4.22; reason: Section S1 A
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Corollary S4.23, p. 33 (PDF 49)

import Mathlib
import Definitions.hex_3b.hex_f3.Def_GeneralQPA_Rates
import Definitions.hex_a6.hex_93.Def_GeneralQPA_Tableaux

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Corollary S4.23 (Extensive deviations from overhang removal), PDF 49. In the setting of
Lemma S4.22 (`δ^∞_{k,k} = 0`), for admissible rates `0 ≤ R^∞_ℓ ≤ δ^∞_{ℓ,ℓ+1} = δ^∞_{k,ℓ+1} − δ^∞_{k,ℓ}`
(`ℓ = k, …, d`, `δ^∞_{d,d+1} = ∞`): `I_n(t) ≤ e^{nΦ + o(n)}`, `Φ ≤ 0`, and `Φ = 0` iff the rates are
those of the saturated asymptotic overhang removal rule (Eq. (S205)): `0` above `k`,
`δ^∞_{ℓ,ℓ+1}` for `k ≤ ℓ < i*`, `R^∞ − δ^∞_{k,i*}` at the terminal row
`i* = min{i | δ^∞_{k,i+1} > R^∞}`, `0` below. -/
theorem corollary_S4_23 {d : ℕ} (k : Fin d) (Rinf δ : Fin d → ℝ) (hR0 : ∀ ℓ, 0 ≤ Rinf ℓ)
    (hRk : ∀ ℓ, ℓ < k → Rinf ℓ = 0) (hδk : δ k = 0) (hδ : ∀ ℓ, k < ℓ → 0 < δ ℓ)
    (hadm : ∀ (ℓ : Fin d) (h : ℓ.val + 1 < d), k ≤ ℓ → Rinf ℓ ≤ δ (nextRow ℓ h) - δ ℓ)
    (ς : ℕ → YD d) (hς : ∀ n, ς n ∈ partitionsOf d n) (mv : ℕ → Fin d → ℕ)
    (hmv : ∀ n (i : Fin d) (h : i.val + 1 < d), (mv n i : ℤ) ≤ ς n i - ς n (nextRow i h))
    (hmlim : ∀ ℓ, Tendsto (fun n : ℕ => (mv n ℓ : ℝ) / n) atTop (𝓝 (Rinf ℓ)))
    (hΔlim : ∀ ℓ, k < ℓ → Tendsto (fun n : ℕ => ((ς n k - ς n ℓ : ℤ) : ℝ) / n) atTop (𝓝 (δ ℓ)))
    (tt : ℕ → ℕ) :
    (∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      intensiveNumerator (ς n) k (mv n) tt ≤
        Real.exp ((n : ℝ) * phiRate k Rinf δ + (n : ℝ) * η n)) ∧
    phiRate k Rinf δ ≤ 0 ∧
    (phiRate k Rinf δ = 0 ↔
      Rinf = overhangRates (fun ℓ => if ℓ < k then 0 else -δ ℓ) k (∑ ℓ, Rinf ℓ)) := by sorry

end GeneralQPA
