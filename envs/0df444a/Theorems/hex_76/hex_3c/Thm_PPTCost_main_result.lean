-- Prove2me | Theorems.hex_76.hex_3c.Thm_PPTCost_main_result
-- name    : PPTCost.main_result
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:46:40.728262+00:00
-- url     : https://prove2.me/theorems/763ce7dc-921b-5df6-a92a-9cf2e7e4a93b
-- title:
--   Main result — $E_{ppt}=LN$ when the bi-negativity is positive, in particular for Werner states
-- statement:
--   Let $LN(\rho)=\log_2\operatorname{tr}|\rho^\Gamma|$ and $Z(\rho)=\operatorname{tr}|\rho^\Gamma|+d_Ad_B\max(0,-\lambda_{\min}(|\rho^\Gamma|^\Gamma))$.
--
--   1. For every state $\rho$ on $\mathbb C^{d_A}\otimes\mathbb C^{d_B}$, $\log_2\operatorname{tr}|\rho^\Gamma|=\log_2Z(\rho)$ if and only if $|\rho^\Gamma|^\Gamma\ge0$.
--   2. If $|\rho^\Gamma|^\Gamma\ge0$, the exact-preparation rates $\frac1n\log_2K_n$ converge and $E_{ppt}(\rho)=LN(\rho)$.
--   3. In particular, for every $d\ge2$ and $p\in[0,1]$ the Werner state $\rho_p$ has $E_{ppt}(\rho_p)=LN(\rho_p)$.
--
--   Here $K_n$ is the least $K\ge1$ such that some PPT-operation maps $\Phi(K)$ exactly onto $\rho^{\otimes n}$.
--
--   Differences from the source:
--   - reading: the bounds 'will not coincide unless the bi-negativity is positive, i.e. if |ρ^Γ|^Γ ≥ 0' → log₂ tr|ρ^Γ| = log₂ Z(ρ) if and only if |ρ^Γ|^Γ is positive semidefinite; reason: 'unless … i.e. if' states both directions; it is the clause used to conclude E_ppt = LN
--   - reading: 'for Werner states, Gaussian states and … any other states for which |ρ^Γ|^Γ ≥ 0 … the entanglement cost for the exact preparation … is given by the logarithmic negativity' → finite-dimensional states with |ρ^Γ|^Γ ≥ 0 and every Werner state; the Gaussian clause is not part of this item; reason: E_ppt, PPT-operations and Z(ρ) (which contains dim(ρ)) are set up only in finite dimensions; Lemma 1 (a separate item) states the Gaussian bi-negativity
--   - encoding: E_ppt(ρ) = LN(ρ) with E_ppt = lim_n r_n → the rates r_n converge in EReal to log₂ tr|ρ^Γ|; reason: this is the paper's definition of E_ppt as a limit
--   - reading: PPT-operations: maps sending PPT states to PPT states (p. 1); CPTP with Γ∘Ψ∘Γ positive (proof, p. 2) → CPTP maps Ψ with Γ∘Ψ∘Γ completely positive (published IsCPPTChannel); reason: the paper follows Rains [12], whose PPT-operations are this class; it is the class of the proof's map
--   - reading: exact preparation inf_Ψ tr|ρ^{⊗n} − Ψ(Φ(2^{r_n n}))| = 0 → some PPT-operation Ψ with Ψ(Φ(K)) = ρ^{⊗n}, K ≥ 1 an integer and r_n = log₂K / n; reason: the PPT-operations from C^K ⊗ C^K form a compact set, so the infimum is attained; Φ(K) needs an integer K
--   - encoding: Werner states in a d × d-dimensional system → d ≥ 2 and p ∈ [0, 1]; reason: the family's denominator d(d−1) vanishes at d = 1; p ∈ [0, 1] is the range of the paper's parameter
--   - encoding: a state on C^{d_A} ⊗ C^{d_B} → finite index types A, B with [Nonempty A] [Nonempty B]; reason: a trace-one matrix needs nonempty factors, so no state is excluded; λ_min needs a nonempty index set
-- source:
--   K. Audenaert, M. B. Plenio, J. Eisert, The entanglement cost under operations preserving the positivity of partial transpose, arXiv:quant-ph/0207146v1, Main result: E_ppt = LN when the bi-negativity is positive (p. 3), p. 3 (PDF p. 3)

import Mathlib
import Definitions.hex_61.hex_88.Def_QAlgorithms_Papers_Independent_Extend50_P16
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_d1.hex_76.Def_PPTCost_Werner

universe u

open Filter Topology
open QAlgorithms
open QAlgorithms.Papers.Independent.Extend50.P16 (BipMat costRate bipartiteLogNegativity logTwoReal priorUpperBound binegativity)

open scoped ComplexOrder

namespace PPTCost

/-- **Main result (arXiv:quant-ph/0207146v1, p. 3): `E_ppt = LN` when the bi-negativity is
positive.**
1. For every state `ρ` on `ℂ^{d_A} ⊗ ℂ^{d_B}`, the two bounds of the Theorem coincide,
   `log₂ tr|ρ^Γ| = log₂ Z(ρ)`, if and only if `|ρ^Γ|^Γ ≥ 0`.
2. If `|ρ^Γ|^Γ ≥ 0`, the exact-preparation rates `(1/n) log₂ K_n` converge and
   `E_ppt(ρ) = LN(ρ) = log₂ tr|ρ^Γ|`.
3. In particular, for every `d ≥ 2` and `p ∈ [0, 1]`, the Werner state `ρ_p` on `ℂ^d ⊗ ℂ^d`
   has `E_ppt(ρ_p) = LN(ρ_p)` (the limit exists). -/
theorem main_result :
    (∀ {A B : Type u} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (rho : BipMat A B),
      IsDensityMatrix rho →
        (bipartiteLogNegativity rho = logTwoReal (priorUpperBound rho) ↔
          (binegativity rho).PosSemidef)) ∧
    (∀ {A B : Type u} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (rho : BipMat A B),
      IsDensityMatrix rho → (binegativity rho).PosSemidef →
        Tendsto (costRate rho) atTop (𝓝 (bipartiteLogNegativity rho))) ∧
    (∀ d : ℕ, 2 ≤ d → ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      Tendsto (costRate (wernerState d p)) atTop
        (𝓝 (bipartiteLogNegativity (wernerState d p)))) := by sorry

end PPTCost
