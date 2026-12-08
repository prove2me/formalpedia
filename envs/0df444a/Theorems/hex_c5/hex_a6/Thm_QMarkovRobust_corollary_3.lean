-- Prove2me | Theorems.hex_c5.hex_a6.Thm_QMarkovRobust_corollary_3
-- name    : QMarkovRobust.corollary_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:06.27985+00:00
-- url     : https://prove2.me/theorems/c5a68a9c-ac93-553a-97b0-c68987820653
-- title:
--   Corollary 3 — $E_P(\rho_{AC})$ is attained with $\dim E,\dim F\le d_B=\operatorname{rank}\rho_{AC}$
-- statement:
--   Let $\varphi_{ABC}$ be a unit vector with $\operatorname{Tr}_B|\varphi\rangle\langle\varphi|=\rho_{AC}$, whose purifying system has dimension $d_B=\operatorname{rank}\rho_{AC}$. Then the entanglement of purification $E_P(\rho_{AC})=\inf_{B\hookrightarrow EF}S(AE)$ (Eq. (50)) is attained at an isometric embedding $V:B\hookrightarrow E\otimes F$ with $\dim E\le d_B$ and $\dim F\le d_B$. That is, $S(AE)$ of $(1\otimes V\otimes1)\varphi$ equals $E_P(\rho_{AC})$ (bits).
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces A, B, C (p. 4) → finite index types A, B, C : Type; operators on A ⊗ B ⊗ C are complex matrices indexed by A × (B × C); reason: every finite-dimensional space is ℂ^n for a finite index set; register order A, B, C fixed for the mission
--   - encoding: S(ρ) = −Tr ρ log ρ with log the binary logarithm (p. 1) → vnEntropy ρ = −Re Tr(ρ · cfc (Real.logb 2) ρ); Real.logb 2 0 = 0 gives 0 log 0 = 0; reason: the trace is real on Hermitian operators; same value on every state
--   - encoding: a pure state ψ_ABC → a unit vector ψ (star ψ ⬝ᵥ ψ = 1) and its density matrix pureState ψ = |ψ⟩⟨ψ|; Δ(ψ) means Delta (pureState ψ); reason: standard identification of pure states with unit vectors
--   - reading: E_P(ρ_AC) = inf over isometric embeddings B ↪ EF of S(AE) for the purification φ_ABC (Eq. (50)) → entPurif ρAC = inf over all finite e, f and all pure states on A × (Fin e × Fin f) × C with AC marginal ρAC of S(AE); reason: every purification arises from φ by an isometry on B after enlarging F, which leaves S(AE) unchanged; the two infima coincide (the brief's admitted equivalent definition)
--   - reading: d_B = rank ρ_AC, φ_ABC a purification of ρ_AC → hypotheses margAC (pureState φ) = ρAC and Fintype.card B = ρAC.rank; reason: the paper's purifying system of minimal dimension
-- source:
--   B. Ibinson, N. Linden, A. Winter, Robustness of quantum Markov chains, arXiv:quant-ph/0611057v1, Corollary 3, p. 9

import Mathlib
import Definitions.hex_84.hex_2b.Def_QMarkovRobust_EntPurif

namespace QMarkovRobust

/-- Ibinson, Linden, Winter, arXiv:quant-ph/0611057v1, Corollary 3 (PDF p. 9). Let `φ_ABC` be a
purification of `ρ_AC` (a unit vector with `Tr_B |φ⟩⟨φ| = ρ_AC`) whose purifying system has
dimension `d_B = rank ρ_AC`. Then the entanglement of purification
`E_P(ρ_AC) = inf_{B ↪ EF} S(AE)` (Eq. (50)) is attained at an isometric embedding
`V : B ↪ E ⊗ F` with `dim E ≤ d_B` and `dim F ≤ d_B`: `S(AE)` of `(1 ⊗ V ⊗ 1) φ` equals
`E_P(ρ_AC)`. -/
theorem corollary_3 {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρAC : Matrix (A × C) (A × C) ℂ) (φ : A × B × C → ℂ) (hφ : IsUnitVec φ)
    (hpur : margAC (pureState φ) = ρAC) (hB : Fintype.card B = ρAC.rank) :
    ∃ e f : ℕ, e ≤ Fintype.card B ∧ f ≤ Fintype.card B ∧
      ∃ V : Matrix (Fin e × Fin f) B ℂ, IsIsometry V ∧
        ((vnEntropy (margAL (embed (1 : Matrix A A ℂ) V (1 : Matrix C C ℂ) (pureState φ))) : ℝ)
          : EReal) = entPurif ρAC := by sorry

end QMarkovRobust
