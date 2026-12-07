-- Prove2me | Theorems.hex_a9.hex_16.Thm_GeneralQPA_lemma_S2_4
-- name    : GeneralQPA.lemma_S2_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:05.819631+00:00
-- url     : https://prove2.me/theorems/a9169d11-9c36-56b9-ae25-76979adbdd52
-- title:
--   Lemma S2.4 — Azuma bound for the normalized RSK row difference
-- statement:
--   Let $w=(w_1,\dots,w_n)$ have i.i.d. letters with law $p$ on $\{1,\dots,d\}$, let $[\varsigma]=\mathrm{sh}_{\mathrm{RSK}}(w)$ be the shape of its Robinson–Schensted–Knuth insertion tableau, and let $\bar\Delta_{k,k+1}=(\varsigma_k-\varsigma_{k+1})/n$ for $1\le k\le d-1$. Then for every $t>0$,
--
--   $$\Pr\big(|\langle\bar\Delta_{k,k+1}\rangle-\bar\Delta_{k,k+1}|\ge t\big)\le 2e^{-nt^2/32}.$$
--
--   The bound follows from bounded differences of the Doob martingale and feeds the nonasymptotic concentration of the row gaps (Lemmas S2.5–S2.7).
--
--   **Formalization Note** The RSK shape is computed by row insertion (each letter bumps the leftmost strictly larger entry); probabilities and expectations are finite sums over words.
--
--   Differences from the source:
--   - reading: 'the sampling procedure under consideration (e.g. [ς] = shRSK(w))' → [ς] = shRSK(w), the RSK insertion shape; reason: the lemma's own example; its law is SW(p,n)
--   - encoding: n ≥ 1 implicit → every n (for n = 0 the probability is 0); reason: no instance changes for n ≥ 1
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Lemma S2.4, p. 10 (PDF 26)

import Mathlib
import Definitions.hex_a6.hex_93.Def_GeneralQPA_Tableaux

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Lemma S2.4 (Azuma's inequality for row differences), PDF 26. Letters `w_1, …, w_n` i.i.d. with
law `p`, `[ς] = shRSK(w)`, `∆̄_{k,k+1} = (ς_k − ς_{k+1})/n`: for every `t > 0`,
`Pr(|⟨∆̄_{k,k+1}⟩ − ∆̄_{k,k+1}| ≥ t) ≤ 2 e^{−n t²/32}` (Eq. (S42)). -/
theorem lemma_S2_4 {d : ℕ} (p : Fin d → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (k : Fin d) (hk : k.val + 1 < d) (n : ℕ) (t : ℝ) (ht : 0 < t) :
    let Δbar : (Fin n → Fin d) → ℝ :=
      fun w => ((shRSK w k - shRSK w (nextRow k hk) : ℤ) : ℝ) / n
    wordAvg p (fun w => if t ≤ |wordAvg p Δbar - Δbar w| then (1 : ℝ) else 0) ≤
      2 * Real.exp (-((n : ℝ) * t ^ 2) / 32) := by sorry

end GeneralQPA
