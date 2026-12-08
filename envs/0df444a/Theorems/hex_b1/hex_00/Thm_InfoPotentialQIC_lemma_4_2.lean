-- Prove2me | Theorems.hex_b1.hex_00.Thm_InfoPotentialQIC_lemma_4_2
-- name    : InfoPotentialQIC.lemma_4_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:02.594821+00:00
-- url     : https://prove2.me/theorems/b1009050-4046-52a8-a585-98acf81cc910
-- title:
--   Lemma 4.2 — under $\mu_p$ the Alice-to-Bob increments are at most $2C_1I_0+C_2rp$
-- statement:
--   There is a universal constant $C_2>0$ such that for every valid safe purified protocol $\Pi$ for AND with at most $r$ messages in which Bob outputs the answer with worst-case error at most $\varepsilon\le1/3$, and every $p\in[0,1/2]$,
--   $$\sum_{i\in I_A}\big(V(\rho_i(p))-V(\rho_{i-1}(p))\big)\le2C_1I_0+C_2\,r\,p,$$
--   where $\rho_i(p)$ are the protocol states under $\mu_p$, $I_0=\mathrm{QIC}(\Pi,\mu_0)$, the reference is $\alpha=\operatorname{diag}(2/3,1/3)$ and $C_1=9$ is the constant of Lemma 4.1.
--
--   Differences from the source:
--   - encoding: safe protocol: input registers kept unchanged and used only as controls (Definition 2.7) → `SafeProtocol`: input-controlled isometries U_x (Alice), U_y (Bob) on the workspaces and a y-controlled final POVM; its QIC and its worst-case error are those of the pure protocol `toPure` (input registers adjoined, Σ_x |x⟩⟨x| ⊗ U_x); reason: a safe protocol is exactly a pure protocol whose isometries have this block form; same instances
--   - reading: log (base unspecified) in S, I, QIC (Definition 2.1) → log₂ (bits); reason: Lemma 6.1 (1 − F ≤ I(X:B)) is false in nats (orthogonal pure states give 1 > ln 2); all statements are consistent in bits, the paper's convention for qubit counts
--   - reading: a protocol 'with r rounds' → at most r messages (`numMessages ≤ r`); reason: the paper counts rounds as individual messages (Section 1.1) and pads to exactly r messages with trivial messages (proof of Theorem 1.1), so 'at most r' is the same class
--   - reading: C₁, 'the' constant of Lemma 4.1 → 9; reason: the proof of Lemma 4.1 fixes C₁ = 9 (p. 16), and Lemma 4.2's statement refers to that constant rather than to a fresh existential one
-- source:
--   Yao and Zhou, Information Potential: A Variational Approach to Quantum Information Complexity, arXiv:2609.39328v2, Lemma 4.2, p. 17

import Mathlib
import Definitions.hex_57.hex_1e.Def_InfoPotentialQIC_AND

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

namespace InfoPotentialQIC

/-- Yao and Zhou, arXiv:2609.39328v2, Lemma 4.2, p. 17. There is a universal `C₂ > 0` such that
for every safe purified protocol `Π` with `r` rounds for AND in which Bob outputs the answer with
worst-case error at most `ε ≤ 1/3`, and every `p ∈ [0, 1/2]`,
`Σ_{i ∈ I_A} (V(ρ_i(p)) − V(ρ_{i−1}(p))) ≤ 2 C₁ I₀ + C₂ r p`, where `ρ_i(p)` are the protocol
states under `μ_p`, `I₀ = QIC(Π, μ₀)` and `C₁ = 9` is the constant of Lemma 4.1. -/
theorem lemma_4_2 :
    ∃ C2 : ℝ, 0 < C2 ∧
      ∀ (r : ℕ) (ε : ℝ), ε ≤ 1 / 3 → ∀ P : SafeProtocol Bool Bool Bool, P.IsValid →
        P.numMessages ≤ r → P.ComputesWithin AND ε →
          ∀ p ∈ Set.Icc (0 : ℝ) (1 / 2),
            P.aliceIncrementSum alphaAND (muP p) ≤ 2 * 9 * P.QIC mu0 + C2 * r * p := by sorry

end InfoPotentialQIC
