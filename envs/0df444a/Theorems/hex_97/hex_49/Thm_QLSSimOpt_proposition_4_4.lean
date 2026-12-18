-- Prove2me | Theorems.hex_97.hex_49.Thm_QLSSimOpt_proposition_4_4
-- name    : QLSSimOpt.proposition_4_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:25.114022+00:00
-- url     : https://prove2.me/theorems/97494b43-2943-513f-95b2-0fa6986fa35b
-- title:
--   Proposition 4.4 — the kernel-reflection transducer S°_P(τ)(I ⊕ U_H ⊕ U_H) has action R_P with catalysts (17) of cost (15)
-- statement:
--   (1) For every Hermitian $H$ on a finite-dimensional space, every $\alpha_H>0$, every known $\tau>0$ and every Hermitian unitary $U_H$ on $B\otimes\mathcal H$ with $(\langle0|_B\otimes I)U_H(|0\rangle_B\otimes I)=H/\alpha_H$: the work unitary $S^\circ_P(\tau)$ of (16) ($\mu=\alpha_H\tau$, shared-workspace labels $\mathcal H_0,\mathcal K_1,\mathcal K_2$) is unitary, and for every public $\xi$ the catalysts $\omega_{1,\xi},\omega_{2,\xi}$ of (17) satisfy
--   $$S^\circ_P(\tau)(I\oplus U_H\oplus U_H)(\xi\oplus\omega_{1,\xi}\oplus\omega_{2,\xi})=R_P\xi\oplus\omega_{1,\xi}\oplus\omega_{2,\xi},\qquad R_P=2P-I,\ P=\Pi_{\ker H},$$
--   $$L_H(\xi)=\|\omega_{1,\xi}\|^2+\|\omega_{2,\xi}\|^2=2\alpha_H\big(\tau\|P\xi\|^2+\|H^+\xi\|^2/\tau\big)\quad(15).$$
--   (2) There is an absolute $C$ such that for every number $b_q$ of signal qubits and every $\mu>0$, a controlled $S^\circ_P$ (on the two label qubits and the $b_q$ signal qubits) has a gate-only circuit with at most $C(b_q+1)$ extra gates and at most $C$ clean ancillas.
--
--   Differences from the source:
--   - generalization: H of (8) and the U_H of Proposition 4.3 → every Hermitian H, every α_H > 0 and every Hermitian unitary U_H with signal-zero block H/α_H on any signal register; reason: the proof (pp. 14-15) uses only U_H² = I, Hermiticity, (14), HH⁺ = I − P, HP = 0; the paper's H and U_H are instances
--   - generalization: "there is a canonical transducer S_P(τ) … one can choose catalyst components ω_{i,ξ}" → the explicit S°_P(τ) of (16) and the explicit catalysts (17) of the proof; reason: the stated objects witness the existential and are what (25) uses; the transduction action R_P is stated relationally through the catalyst identity for every ξ
--   - encoding: direct sums H₀ ⊕ K₁ ⊕ K₂ (and the five spaces of (23)) in one shared workspace with a label register → label ⊗ signal ⊗ GD index types (`Fin 3 × β`, `Fin 8 × β`); the work unitaries act as the identity off the active spaces; reason: the shared-workspace tables of pp. 14 and 18; identity on unused label/signal states as stated for labels 5-7 (p. 18)
--   - encoding: H⁺ (Moore–Penrose pseudoinverse) and P = Π_{ker H} → `pinv H` = (H†H)⁺H† with the spectral pseudoinverse of the Hermitian H†H, and `kerProj H` the matrix of the orthogonal projection onto ker H; reason: Mathlib has no matrix pseudoinverse; for Hermitian H this is the spectral pseudoinverse of §2.1
--   - reading: O(·) / Ω(·) bounds and "absolute constant" → one absolute constant (C > 0, or c > 0 for Ω) chosen before every parameter and before the instance; reason: standard absolute-constant reading of the asymptotic notation (pp. 6-33); never a per-parameter constant
--   - reading: "A controlled implementation of S°_P(τ) uses O(a + 1) extra gates" → ≤ C(b_q + 1) one- and two-qubit gates (no queries) and ≤ C clean ancillas for the controlled work unitary on 2 label qubits and b_q signal qubits; reason: b_q = a + O(1) signal qubits (Proposition 4.3), so C(b_q + 1) = O(a + 1)
-- source:
--   Gao, Ji, Liu, Simultaneously Query-Optimal Quantum Linear-System Algorithm, arXiv:2609.33686v1, Proposition 4.4, p. 14

import Mathlib
import Definitions.hex_d8.hex_c1.Def_QLSSimOpt_QueryModel
import Definitions.hex_b7.hex_6f.Def_QLSSimOpt_Transducer

set_option autoImplicit false

open QAlgorithms Matrix
open scoped ComplexConjugate

namespace QLSSimOpt

/-- Proposition 4.4 (kernel-reflection transducer), arXiv:2609.33686v1, p. 14, for the explicit
work unitary (16) and catalysts (17) of its proof (pp. 14–15), in the shared-workspace encoding
(labels `𝓗₀, 𝒦₁, 𝒦₂`; `B = |b₀⟩` on `𝓗₀`). For every Hermitian `H`, `α_H > 0`, known `τ > 0` and
Hermitian unitary `U_H` with `(⟨b₀|_B ⊗ I)U_H(|b₀⟩_B ⊗ I) = H/α_H`: `S°_P(τ)` is unitary, and for
every public `ξ`, `S°_P(τ)(I ⊕ U_H ⊕ U_H)(ξ ⊕ ω_{1,ξ} ⊕ ω_{2,ξ}) = R_Pξ ⊕ ω_{1,ξ} ⊕ ω_{2,ξ}`
(`R_P = 2P − I`, `P = Π_{ker H}`) with `‖ω_{1,ξ}‖² + ‖ω_{2,ξ}‖² = 2α_H(τ‖Pξ‖² + ‖H⁺ξ‖²/τ)`.
Moreover a controlled `S°_P(τ)` (on the two label qubits and the `bq` signal qubits) has a circuit
of at most `C(bq + 1)` extra gates, with at most `C` clean ancillas. -/
theorem proposition_4_4 :
    (∀ {β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] (b₀ : β)
        (H : Matrix γ γ ℂ) (αH τ : ℝ) (UH : Matrix (β × γ) (β × γ) ℂ),
        H.IsHermitian → 0 < αH → 0 < τ → IsHermBlockUnitary b₀ UH (((αH⁻¹ : ℝ) : ℂ) • H) →
          kernelWork (γ := γ) αH τ b₀ ∈ Matrix.unitaryGroup ((Fin 3 × β) × γ) ℂ ∧
          ∀ ξ : EuclideanSpace ℂ γ,
            act (kernelWork αH τ b₀ * kernelOracle UH)
                (embed3 b₀ ξ (kernelCat1 αH τ b₀ H (kerProj H) UH ξ)
                  (kernelCat2 αH τ b₀ H (kerProj H) UH ξ)) =
              embed3 b₀ (act (reflProj (kerProj H)) ξ) (kernelCat1 αH τ b₀ H (kerProj H) UH ξ)
                (kernelCat2 αH τ b₀ H (kerProj H) UH ξ) ∧
            ‖kernelCat1 αH τ b₀ H (kerProj H) UH ξ‖ ^ 2 +
                ‖kernelCat2 αH τ b₀ H (kerProj H) UH ξ‖ ^ 2 =
              2 * αH * (τ * ‖act (kerProj H) ξ‖ ^ 2 + ‖act (pinv H) ξ‖ ^ 2 / τ)) ∧
    (∃ C : ℕ, ∀ (bq : ℕ) (μ : ℝ), 0 < μ →
      ∃ (r : ℕ) (c : OracleCircuit Empty Empty.elim ((1 + (2 + bq)) + r)),
        r ≤ C ∧ c.gates ≤ C * (bq + 1) ∧
          ImplementsClean (c.mat fun o => o.elim) (ctrlMat (kernelWorkQ μ bq))) := by sorry

end QLSSimOpt
