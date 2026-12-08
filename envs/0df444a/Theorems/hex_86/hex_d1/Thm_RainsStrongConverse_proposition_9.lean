-- Prove2me | Theorems.hex_86.hex_d1.Thm_RainsStrongConverse_proposition_9
-- name    : RainsStrongConverse.proposition_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:14.028861+00:00
-- url     : https://prove2.me/theorems/86d1f97a-171d-5b92-b05c-6ba5418d11c9
-- title:
--   Proposition 9 — strong converse exponent $\liminf_n-\frac1n\log F\ge\sup_{\alpha>1}\frac{\alpha-1}{\alpha}(r-\widetilde R_\alpha(\mathcal N))$
-- statement:
--   Let $\mathcal N$ be a channel and $(\mathcal C_n)_n$ any sequence of codes, $\mathcal C_n$ a CPPP assisted EG code for $\mathcal N^{\otimes n}$, with rate $r=\liminf_{n\to\infty}\frac1n\log|\mathcal C_n|$. Then
--   $$\liminf_{n\to\infty}\Big(-\frac1n\log F(\mathcal C_n,\mathcal N^{\otimes n})\Big)\ \ge\ \sup_{\alpha>1}\frac{\alpha-1}{\alpha}\big(r-\widetilde R_\alpha(\mathcal N)\big),$$
--   as extended reals ($-\log0=+\infty$, and $r=+\infty$ is allowed).
--
--   Differences from the source:
--   - encoding: code sequences {C_n}_{n∈ℕ}, ℕ = {1, 2, …} → code sequences indexed by all n ∈ ℕ including 0; reason: the n = 0 term never affects a liminf or a limit; same rates and conclusions
--   - encoding: −(1/n) log F(C_n, N^{⊗n}) → (1/n) · negLog2 F in EReal, with −log 0 = +∞; reason: Lean convention; Real.logb 2 0 = 0 would be a junk value; same instances
--   - reading: LOCC operations, defined only by citation of [37], [38] → finite-round LOCC: the closure of one-way rounds (finite instrument on one side, conditioned channel on the other) under composition; reason: the paper gives no definition; this is the standard finite-round class of [37], [38]
--   - encoding: real-valued quantities, with +∞ where a support condition fails → EReal values for D, D̃α, R, R̃α, I_c and the capacities; reason: Lean convention; extended reals carry +∞ and keep empty infima/suprema from defaulting to 0; same instances
--   - encoding: sup over finite reference systems R (pure φ_RA for I_c, states ρ_RA otherwise) → sup over R = ℂ^k, k ∈ ℕ; reason: every finite system is some ℂ^k up to relabelling, which changes no entropy or divergence value; same instances
--   - encoding: auxiliary systems Ã, B̃ of arbitrary dimension chosen by the code → Ã = ℂ^{ta}, B̃ = ℂ^{tb} with ta, tb ∈ ℕ chosen by the code; reason: every finite system is some ℂ^k up to relabelling; same codes
--   - encoding: a fixed maximally entangled state Φ of Schmidt rank M → the standard-basis vector M^{-1/2} Σ_x |x⟩|x⟩; reason: any fixed choice differs by a local unitary, which an LO or LOCC decoder absorbs; same capacities
-- source:
--   Tomamichel, Wilde, Winter, Strong Converse Rates for Quantum Communication, arXiv:1406.2946v4, Proposition 9, p. 8

import Mathlib
import Definitions.hex_46.hex_59.Def_RainsStrongConverse_Entropies
import Definitions.hex_16.hex_2b.Def_RainsStrongConverse_Codes

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace RainsStrongConverse

/-- arXiv:1406.2946v4, Proposition 9 (p. 8): for every sequence of CPPP assisted EG codes `C_n`
for `N^{⊗n}` with rate `r = liminf_n (1/n) log|C_n|`,
`liminf_n (−(1/n) log F(C_n, N^{⊗n})) ≥ sup_{α>1} ((α−1)/α)(r − R̃_α(N))` (70), in `EReal`
(`−log 0 = +∞`, `r = +∞` allowed). -/
theorem proposition_9 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (N : QMap a b) (hN : IsCPTP N) (C : CodeSeq a b)
    (hC : ∀ n, (C n).Admissible .cppp) :
    (⨆ (α : ℝ) (_ : 1 < α), (((α - 1) / α : ℝ) : EReal) * (codeRate C - renyiRainsInfo α N)) ≤
      liminf (fun n : ℕ => (((1 : ℝ) / n : ℝ) : EReal) * negLog2 (fidSeq C N n)) atTop := by sorry

end RainsStrongConverse
