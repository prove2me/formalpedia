-- Prove2me | Theorems.hex_78.hex_44.Thm_CitySIS_com_hiding
-- name    : CitySIS.com_hiding
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:30:55.328176+00:00
-- url     : https://prove2.me/theorems/78445682-a755-530c-a04e-f875b0f64e62
-- title:
--   Statistical hiding of the commitment $\mathsf{Com}_A(\mu;\rho) = A(\mu \Vert \rho)$
-- statement:
--   Let $q \ge 1$ and let the key $A = [A_1 \mid A_2]$ be uniform in $\mathbb{Z}_q^{n\times(\iota_1 \sqcup \iota_2)}$, with $m_2 = |\iota_2|$. A hiding adversary $C$ (computationally unbounded) sees $A$, chooses messages $\mu_0, \mu_1 \in \{0,1\}^{\iota_1}$, receives $\mathsf{Com}_A(\mu_b;\rho) = A_1\mu_b + A_2\rho$ for uniform $\rho \in \{0,1\}^{\iota_2}$, and outputs a bit. Its advantage, the absolute difference of its acceptance probabilities for $b = 0$ and $b = 1$, satisfies $$\mathsf{Adv}^{\mathrm{hide}}(C) \le \sqrt{q^n/2^{m_2}}.$$
-- source:
--   A. Kawachi, K. Tanaka, K. Xagawa, Concurrently secure identification schemes based on the worst-case hardness of lattice problems, ASIACRYPT 2008, https://doi.org/10.1007/978-3-540-89255-7_23; R. Impagliazzo, L. Levin, M. Luby, Pseudo-random generation from one-way functions, STOC 1989, https://doi.org/10.1145/73007.73009 (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_cc.hex_05.Def_CitySIS

namespace CitySIS

/-- **Statistical hiding of the commitment `Com_A(μ; ρ) = A (μ ‖ ρ)`** (Kawachi–Tanaka–Xagawa
2008). Every hiding adversary, with unbounded computation and messages chosen depending on the
key, has advantage at most `√(q ^ n / 2 ^ |ι₂|)`, where `ρ ∈ {0,1}^ι₂`. -/
theorem com_hiding {q n : ℕ} [NeZero q] {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (C : HideAdv q n ι₁ ι₂) :
    advHide C ≤ Real.sqrt ((q : ℝ) ^ n / 2 ^ Fintype.card ι₂) := by
  sorry

end CitySIS
