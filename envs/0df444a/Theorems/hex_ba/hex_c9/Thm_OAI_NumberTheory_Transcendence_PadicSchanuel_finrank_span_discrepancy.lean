-- Prove2me | Theorems.hex_ba.hex_c9.Thm_OAI_NumberTheory_Transcendence_PadicSchanuel_finrank_span_discrepancy
-- name    : OAI.NumberTheory.Transcendence.PadicSchanuel.finrank_span_discrepancy
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-14T12:27:13.483524+00:00
-- url     : https://prove2.me/theorems/bac9c2b1-0713-56fd-9684-41c9666abdf7
-- title:
--   Theorem A (rank identity) — the discrepancies $\omega(z_i)$ span a space of dimension $r(z)$
-- statement:
--   OpenAI, p. 1: “*In fact, if $\mathrm{d}$ is the universal derivation of $\mathbb{C}_p$ over $\mathbb{Q}$, then* $\omega(u) = \frac{\mathrm{d}E(u)}{E(u)} - \mathrm{d}u$ *satisfies* $\dim_{\mathbb{C}_p}\langle \omega(z_1), \dots, \omega(z_n) \rangle_{\mathbb{C}_p} = r(z)$.” The standing hypothesis is that of the sentence before it: “For every $z \in D_p^n$”.
--
--   The statement: for every prime $p$, every $n$ and every $n$-tuple $z$ of elements of $\mathbb{C}_p$ with $\|z_i\| < p^{-1/(p-1)}$ for all $i$ (`expRadius p`), the $\mathbb{C}_p$-linear span, inside the module $\Omega_{\mathbb{C}_p/\mathbb{Q}}$ of Kähler differentials, of the elements $\omega(z_i) = \exp(z_i)^{-1}\,\mathrm{d}(\exp z_i) - \mathrm{d}z_i$ (`discrepancy`) has dimension over $\mathbb{C}_p$ (`Module.finrank`) equal to the rational rank $r(z)$ (`rationalRank z`).
--
--   *Formalization note.* As for the first assertion of Theorem A, the disk $D_p$ is written as the norm condition $\|z_i\| < p^{-1/(p-1)}$ and $E$ is Mathlib's `NormedSpace.exp`, which agrees with $\exp_p$ on $D_p$. The universal derivation $\mathrm{d}$ is that of Mathlib's `KaehlerDifferential`, with values in $\Omega_{\mathbb{C}_p/\mathbb{Q}}$; the sign of $\omega$ is the paper's.
-- source:
--   OpenAI, The p-adic Schanuel conjecture, OpenAI Math Release preprint, December 9, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/paper.pdf, p. 1, Theorem A (second assertion); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/PadicSchanuel.lean (result family 382), Apache License 2.0

import Definitions.hex_bf.hex_00.Def_PadicSchanuel
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Analysis.Normed.Field.Instances

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open PadicComplex NormedSpace KaehlerDifferential

theorem finrank_span_discrepancy (p : ℕ) [Fact p.Prime] (n : ℕ) (z : Fin n → ℂ_[p])
    (hz : ∀ i, ‖z i‖ < expRadius p) :
    Module.finrank ℂ_[p] (Submodule.span ℂ_[p] (Set.range (discrepancy ∘ z))) = rationalRank z := by
  sorry

end OAI.NumberTheory.Transcendence.PadicSchanuel
