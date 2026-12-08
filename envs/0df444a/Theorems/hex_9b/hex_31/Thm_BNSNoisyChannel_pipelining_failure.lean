-- Prove2me | Theorems.hex_9b.hex_31.Thm_BNSNoisyChannel_pipelining_failure
-- name    : BNSNoisyChannel.pipelining_failure
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:46:38.041107+00:00
-- url     : https://prove2.me/theorems/9b31d099-6ba2-5fde-beb0-4094322ac804
-- title:
--   Example 1 (failure of the pipelining inequality) (corrected: $I(\mathcal C(\rho),\mathcal N)=S(\rho)-1$ in (7.51))
-- statement:
--   (i) For trace-preserving operations $\mathcal E_1,\mathcal E_2$ and a density operator $\rho$, the pipelining inequality $I(\rho,\mathcal E_2\circ\mathcal E_1)\le I(\mathcal E_1(\rho),\mathcal E_2)$ (7.44) holds if and only if $S_e(\mathcal E_1(\rho),\mathcal E_2)\le S_e(\rho,\mathcal E_2\circ\mathcal E_1)$ (7.45).
--
--   (ii) On $\mathbb C^4$, the channel $\mathcal N$ of (7.47) and the encoding $\mathcal C$ of (7.48) are trace-preserving, and every density operator $\rho$ supported in $\operatorname{span}\{|1\rangle,|2\rangle\}$ ($P_{12}\rho P_{12}=\rho$) satisfies $(\mathcal N\circ\mathcal C)(\rho)=\rho$ (7.49), $I(\rho,\mathcal N\circ\mathcal C)=S(\rho)$ (7.50), $I(\mathcal C(\rho),\mathcal N)=S(\rho)-1$ (7.51, corrected) and hence $I(\rho,\mathcal N\circ\mathcal C)>I(\mathcal C(\rho),\mathcal N)$ (7.52): the pipelining inequality fails.
--
--   Differences from the source:
--   - correction: (7.51) I(C(rho), N) = 2S(rho) − 1 → I(C(rho), N) = S(rho) − 1; reason: C(rho) = (rho + U rho U†)/2 has N(C(rho)) = rho, and N's Kraus operators P12, U†P34 give W = diag(1/2, 1/2), so S_e(C(rho), N) = 1 and I = S(rho) − 1. Counterexample to the printed value: rho = P12/2 has S(rho) = 1, printed 2S − 1 = 1, true value 0. The conclusion (7.52) is unaffected
--   - generalization: 'Thus there exist states rho such that I(rho, N o C) > I(C(rho), N)' → the strict inequality and (7.49)–(7.51) for every density operator supported in span{|1>, |2>}; reason: the paper's computation holds for every such rho; any one of them is the existence claim
--   - reading: 'the truth of (7.44) is equivalent to (7.45)' → an equivalence for all trace-preserving E1, E2 and density rho; reason: the paper states it for the general two-stage process of (7.42); trace preservation makes both normalizations trivial so both sides share S((E2 o E1)(rho))
--   - generalization: clause (i): E1, E2 on a d-dimensional Q with Q′ also d-dimensional (convention, p. 3) → E1 from C^a to C^b and E2 from C^b to C^c, arbitrary finite spaces; reason: the paper states (p. 14) that all its results go through for different input and output spaces; equal spaces are the paper's case, so the statement specializes to it
-- source:
--   Barnum, Nielsen, Schumacher, Information transmission through a noisy quantum channel, arXiv:quant-ph/9702049v1, Example 1 (failure of the pipelining inequality, Sec. VII D), p. 12

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations
import Definitions.hex_08.hex_9c.Def_BNSNoisyChannel_Examples

open Matrix Filter Topology
open scoped ComplexOrder

namespace BNSNoisyChannel

/-- Sec. VII D, Example 1 (failure of the pipelining inequality), Eqs. (7.43)–(7.52), p. 12.

(i) For trace-preserving `E₁`, `E₂` and a density `ρ`, the pipelining inequality
`I(ρ, E₂ ∘ E₁) ≤ I(E₁(ρ), E₂)` (7.44) holds iff `S_e(E₁(ρ), E₂) ≤ S_e(ρ, E₂ ∘ E₁)` (7.45).

(ii) On `ℂ⁴`, the channel `N` (7.47) and the encoding `C` (7.48) are trace-preserving, and every
density `ρ` supported in `span{|1⟩, |2⟩}` has `(N ∘ C)(ρ) = ρ` (7.49), `I(ρ, N ∘ C) = S(ρ)` (7.50),
`I(C(ρ), N) = S(ρ) − 1` (corrected (7.51); printed `2S(ρ) − 1`), hence
`I(ρ, N ∘ C) > I(C(ρ), N)` (7.52). -/
theorem pipelining_failure :
    (∀ {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c]
        [DecidableEq c] (E₁ : Op a b) (E₂ : Op b c), IsChannel E₁ → IsChannel E₂ →
        ∀ ρ : Matrix a a ℂ, IsDensity ρ →
          (coherentInfo ρ (E₂ ∘ E₁) ≤ coherentInfo (E₁ ρ) E₂ ↔
            entropyExchange (E₁ ρ) E₂ ≤ entropyExchange ρ (E₂ ∘ E₁))) ∧
    IsChannel ex1Channel ∧ IsChannel ex1Encoding ∧
    ∀ ρ : Matrix (Fin 4) (Fin 4) ℂ, IsDensity ρ → P12 * ρ * P12 = ρ →
      (ex1Channel ∘ ex1Encoding) ρ = ρ ∧
      coherentInfo ρ (ex1Channel ∘ ex1Encoding) = entropy ρ ∧
      coherentInfo (ex1Encoding ρ) ex1Channel = entropy ρ - 1 ∧
      coherentInfo (ex1Encoding ρ) ex1Channel < coherentInfo ρ (ex1Channel ∘ ex1Encoding) := by sorry

end BNSNoisyChannel
