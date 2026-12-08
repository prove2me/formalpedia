-- Prove2me | Theorems.hex_84.hex_66.Thm_NestedCollisionTS_theorem_8_11
-- name    : NestedCollisionTS.theorem_8_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:15:06.669799+00:00
-- url     : https://prove2.me/theorems/8466a31b-fab4-55cd-9619-f4586276c80c
-- title:
--   Theorem 8.11 — with S-qubit advice, recognizing a random ℓ-tuple of sum y_H succeeds with probability O(S^{2ℓ}/M^ℓ) + O((ST)^{ℓ+1}/N)^S
-- statement:
--   **Theorem 8.11** (arXiv:2602.23763v3, p. 49). Take any $\{y_H\}$, any algorithm $\mathcal A'$ with $T$ oracle queries and $T$ `Output` operations where $T=\Omega(S^{2\ell})$, and any $S$-qubit advice $|\psi_{st}\rangle$. Then
--   $$P^{(1)}_{\mathsf{FlipTest}}=\|\Pi^{\mathcal A',\{y_H\}}_{\mathsf{FlipTest}}(|\psi_{st}\rangle|0\rangle_A|0\rangle_S|0\rangle_B)\|^2\le O(S^{2\ell}/M^\ell)+O((ST)^{\ell+1}/N)^S.$$
--
--   Lean: $\ell\ge1$ and $c_T>0$ are fixed first, then $C$ and $N_*$, with $N=2^n\ge N_*$, $S\ge1$, $|Q|=2^S$ and $T\ge c_TS^{2\ell}$. The constant of the second $O$ is inside the power.
--
--   Differences from the source:
--   - encoding: "T = Ω(S^{2ℓ})" and the two O's → ∀ c_T, ∃ C N_*: T ≥ c_T S^{2ℓ}; bound C S^{2ℓ}/M^ℓ + (C (ST)^{ℓ+1}/N)^S; reason: standing asymptotic convention of the plan (BRIEF standing assumption 1)
--   - encoding: 𝒜' a unitary on XUWARD with PhO queries and Output operations (p. 38) → a list of unitaries on Q × A, PhO queries and Output operations, each reading x, u through a port into Q × A; Gen the Householder reflection mapping |0⟩ to the uniform superposition; reason: format of the registers; every quantity uses Gen only on |0⟩_S and through Gen† followed by Π_reset or a norm
--   - encoding: S-qubit advice → Q with Fintype.card Q = 2^S, S ≥ 1, and a unit vector |ψ_{H,r̂}⟩ on Q for every H, r̂; reason: p. 38
-- source:
--   Hao, Huang, Liu, On the Need for (Quantum) Memory with Short Outputs, arXiv:2602.23763v3, Theorem 8.11, p. 49

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_70.hex_c3.Def_NestedCollisionTS_Models
import Definitions.hex_cf.hex_84.Def_NestedCollisionTS_Compressed
import Definitions.hex_a9.hex_9a.Def_NestedCollisionTS_Advice

set_option autoImplicit false

open NestedCollisionTS

namespace NestedCollisionTS

/-- **Theorem 8.11** (arXiv:2602.23763v3, p. 49; success probability in finding a random `ℓ`-tuple
with advice). For all `{y_H}` and all algorithms `𝒜'` with `T` oracle queries and `T` `Output`
operations where `T = Ω(S^{2ℓ})`, and any `S`-qubit advice `|ψ_st⟩`, the probability that `𝒜'`
succeeds in finding a randomly generated `ℓ`-tuple of sum `y_H` is
`P^{(1)}_{FlipTest} = ‖Π^{𝒜',{y_H}}_{FlipTest}(|ψ_st⟩|0⟩_A|0⟩_S|0⟩_B)‖² ≤ O(S^{2ℓ}/M^ℓ) + O((ST)^{ℓ+1}/N)^S`.

Reading: `ℓ ≥ 1` and `c_T > 0` fixed first; `C > 0` and `N_*` depend only on them; `N = 2^n ≥ N_*`;
`S ≥ 1`, `|Q| = 2^S`; `T ≥ c_T S^{2ℓ}`; the constant of the second `O` is inside the power. -/
theorem theorem_8_11 (l : ℕ) (hl : 1 ≤ l) (cT : ℝ) (hcT : 0 < cT) :
    ∃ C : ℝ, 0 < C ∧ ∃ Nstar : ℕ, ∀ {Q : Type} [Fintype Q] [DecidableEq Q] (n M S T : ℕ)
      [NeZero M], Nstar ≤ 2 ^ n → 1 ≤ S → Fintype.card Q = 2 ^ S → cT * (S : ℝ) ^ (2 * l) ≤ T →
      ∀ (A' : AdvAlg Q M l n) (yH : DStd M n → Fin (2 ^ n))
        (adv : DStd M n → OutReg M l 1 → Q → ℂ), A'.Bounded T → IsAdvice adv →
        pFlip A' yH adv 1 ≤
          C * (S : ℝ) ^ (2 * l) / (M : ℝ) ^ l +
            (C * ((S : ℝ) * T) ^ (l + 1) / 2 ^ n) ^ S := by sorry

end NestedCollisionTS
