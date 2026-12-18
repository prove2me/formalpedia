-- Prove2me | Theorems.hex_c4.hex_50.Thm_UnivCorrDetect_proposition_8
-- name    : UnivCorrDetect.proposition_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:00.510043+00:00
-- url     : https://prove2.me/theorems/c450cda6-f7f6-58ab-9be3-d86f7e17252d
-- title:
--   Proposition 8 — semi-universal correlation detector (corrected: type-I prefactor $1/\mathrm{poly}(n)\to C(n+1)^k$)
-- statement:
--   Let $A$, $B$ be finite-dimensional systems. There are constants $C$ and $k$, depending only on $A$ and $B$, with the following property. For every $a>0$ and every state $\rho_B\in\mathcal D(\mathcal H_B)$ there is a sequence of projectors $P^n(a,\rho_B)$ on $(A\times B)^{\otimes n}$ such that, for every bipartite state $\rho_{AB}$ with $\operatorname{Tr}_A\rho_{AB}=\rho_B$, every $t\in(0,1)$ and every $n$,
--   $$\operatorname{Tr}[\rho_{AB}^{\otimes n}(I-P^n(a,\rho_B))]\le C(n+1)^k\,2^{-nt(\overline I^{\downarrow}_{1-t}(B:A)_\rho-a)},\qquad \operatorname{Tr}[(\rho_A^{\otimes n}\otimes\rho_B^{\otimes n})P^n(a,\rho_B)]\le C(n+1)^k\,2^{-na},$$
--   with $\overline I^{\downarrow}_\alpha(B:A)_\rho=\inf_{\sigma_A}\overline D_\alpha(\rho_{AB}\|\sigma_A\otimes\rho_B)$ (Eq. (52)).
--
--   Differences from the source:
--   - correction: Tr[ρ_AB^{⊗n}(I − P^n(a, ρ_B))] ≤ (1/poly(n)) 2^{−nt(Ī↓_{1−t}(B:A)_ρ − a)} → ≤ C (n+1)^k 2^{−nt(Ī↓_{1−t}(B:A)_ρ − a)}; reason: the proof obtains the type-I bound from ρ ≤ poly(n)·σ (ρ_AB^{⊗n} ≤ poly(n)σ^{U,n}, proof of Prop. 8, p. 9), which yields a factor poly(n)^t ≥ 1, never 1/poly(n). Counterexample to the print: take a product state ρ_AB = ρ_A⊗ρ_B, so ρ_A^{⊗n}⊗ρ_B^{⊗n} = ρ_AB^{⊗n} and Ī↓_{1−t}(B:A) = 0. Then type I + type II = 1 for every test, while letting t → 0 the printed bounds force type I ≤ 1/poly(n) and type II ≤ poly(n)2^{−na}, whose sum is below 1 for large n for every polynomial with poly(n) → ∞. The applications (Eqs. (69), (92), (113), (139)) need only a polynomial factor
--   - reading: poly(n) in both bounds → one factor C(n+1)^k, with C, k chosen before a, ρ_B and ρ_AB (depending only on A and B); reason: the proof's dominance constants (Eqs. (17)–(18)) depend only on d_A, d_B
--   - reading: a projector P^n(a, ρ_B) → a sequence n ↦ P^n(a, ρ_B) chosen before ρ_AB and t; reason: Eq. (48) defines it from a, n and ρ_B only
--   - encoding: 2^{−nt(Ī↓ − a)} with Ī↓ ∈ (−∞, +∞] → the bound for every real y ≤ Ī↓ (EReal), with 2^{−nt(y−a)}; reason: equivalent to the bound at Ī↓ itself with 2^{−∞} = 0
--   - encoding: ρ_A^{⊗n} ⊗ ρ_B^{⊗n} on A^n B^n → (ρ_A ⊗ ρ_B)^{⊗n} on (A × B)^n; reason: the same operator after reordering registers
-- source:
--   Kaito Watanabe, Takaya Matsuura, Ryuji Takagi, All you need is the universal correlation detector: A unified approach to universalize communication protocols over quantum channels, arXiv:2609.29954v1, Proposition 8, p. 9

import Mathlib
import Definitions.hex_65.hex_c1.Def_UnivCorrDetect_Basic
import Definitions.hex_72.hex_5f.Def_UnivCorrDetect_PetzRenyi

open scoped Kronecker

namespace UnivCorrDetect

/-- arXiv:2609.29954v1, Proposition 8, p. 9 (corrected: type-I prefactor `1/poly(n)` →
`C (n+1)^k`). Semi-universal correlation detector: for finite systems `A`, `B` there are constants
`C`, `k` (depending only on `A` and `B`) such that for every `a > 0` and every state `ρ_B` there is
a sequence of projectors `P^n(a, ρ_B)` on `(A × B)^{⊗n}` with, for every bipartite state `ρ_{AB}`
with `Tr_A ρ_{AB} = ρ_B`, every `t ∈ (0,1)` and every `n`,
`Tr[ρ_{AB}^{⊗n}(I − P^n(a, ρ_B))] ≤ C (n+1)^k 2^{−nt(Ī↓_{1−t}(B:A)_ρ − a)}` and
`Tr[(ρ_A^{⊗n} ⊗ ρ_B^{⊗n}) P^n(a, ρ_B)] ≤ C (n+1)^k 2^{−na}`,
with `Ī↓_{1−t}(B:A)_ρ = inf_{σ_A} D̄_{1−t}(ρ_{AB} ‖ σ_A ⊗ ρ_B)` (Eq. (52)). The type-I bound is
written for every real `y ≤ Ī↓_{1−t}(B:A)_ρ`. -/
theorem proposition_8 (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] :
    ∃ (C : ℝ) (k : ℕ), ∀ a : ℝ, 0 < a → ∀ ρB : Matrix B B ℂ, QAlgorithms.IsDensityMatrix ρB →
      ∃ P : (n : ℕ) → Matrix (Fin n → A × B) (Fin n → A × B) ℂ, (∀ n, IsProjector (P n)) ∧
        ∀ ρ : Matrix (A × B) (A × B) ℂ, QAlgorithms.IsDensityMatrix ρ →
          QAlgorithms.traceLeft ρ = ρB →
          ∀ t : ℝ, 0 < t → t < 1 → ∀ n : ℕ,
            (∀ y : ℝ, (y : EReal) ≤ petzRenyiMIFirst (1 - t) ρ →
              (tensorPow ρ n * (1 - P n)).trace.re ≤
                C * ((n : ℝ) + 1) ^ k * (2 : ℝ) ^ (-((n : ℝ) * t * (y - a)))) ∧
            (tensorPow (QAlgorithms.traceRight ρ ⊗ₖ ρB) n * P n).trace.re ≤
              C * ((n : ℝ) + 1) ^ k * (2 : ℝ) ^ (-((n : ℝ) * a)) := by sorry

end UnivCorrDetect
