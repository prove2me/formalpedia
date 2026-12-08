-- Prove2me | Theorems.hex_94.hex_d7.Thm_QLSSimOpt_proposition_4_8
-- name    : QLSSimOpt.proposition_4_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:25.517111+00:00
-- url     : https://prove2.me/theorems/94d71060-d3fd-5695-aacd-6d3250866c7b
-- title:
--   Proposition 4.8 — the preparation transducer S of (25): S(e ⊕ ω) = ψ ⊕ ω, ⟨u,ψ⟩ > 1/30, L_H < 8κ, L_e ≤ κ/(8ŝ) ≤ κ/(3s), W < 9κ
-- statement:
--   (1) Under the upper-bound normalization ($\kappa\ge2$, $A$ Hermitian invertible, $\|A\|\le1$, $\|A^{-1}\|\le\kappa$, $\|b\|=1$) with $3s/8\le\hat s\le5s/2$, $s=\|A^{-1}b\|$, for every Hermitian unitary $U_H$ with $(\langle0|_B\otimes I)U_H(|0\rangle_B\otimes I)=H/\alpha_H$ and $R_e=2|e\rangle\langle e|-I$: with $\tau=\hat s$, $r$ of (21), $U=-R_eR_P$, $q$, $\psi$ (p. 18), $\omega_{1,q},\omega_{2,q}$ of (17) and $\omega=q\oplus\omega_{1,q}\oplus\omega_{2,q}\oplus R_Pq$ (22), the transducer $S=S^\circ\mathcal O$ of (25) satisfies $S(e\oplus\omega)=\psi\oplus\omega$, $\|\psi\|=1$, $\langle u,\psi\rangle$ real and $>1/30$ (26); $L_H=\|\omega_{1,q}\|^2+\|\omega_{2,q}\|^2<8\kappa$, $L_e=\|R_Pq\|^2\le\kappa/(8\hat s)\le\kappa/(3s)$, $W=\|\omega\|^2<9\kappa$ (27).
--   (2) There is an absolute $C$ such that for every number $b_q$ of signal qubits, $\kappa\ge2$ and $\hat s>0$, a controlled $S^\circ_{SB}$ (three label qubits, $b_q$ signal qubits; $S^\circ=S^\circ_{SB}\otimes I_{GD}$) has a gate-only circuit with at most $C(b_q+1)$ extra gates and at most $C$ clean ancillas.
--
--   Differences from the source:
--   - generalization: U_H of Proposition 4.3 → every Hermitian unitary U_H with signal-zero block H/α_H on any signal register; reason: the proof (p. 19) uses only (14), U_H² = I and Hermiticity; the paper's U_H is an instance
--   - encoding: direct sums H₀ ⊕ K₁ ⊕ K₂ (and the five spaces of (23)) in one shared workspace with a label register → label ⊗ signal ⊗ GD index types (`Fin 3 × β`, `Fin 8 × β`); the work unitaries act as the identity off the active spaces; reason: the shared-workspace tables of pp. 14 and 18; identity on unused label/signal states as stated for labels 5-7 (p. 18)
--   - encoding: C^d, H_GD, finite-dimensional Hilbert spaces → vectors and matrices indexed by an arbitrary finite type (`EuclideanSpace ℂ ι`, `Matrix ι ι ℂ`); reason: every finite-dimensional space is such a space and every such type is one; same instances
--   - encoding: H⁺ (Moore–Penrose pseudoinverse) and P = Π_{ker H} → `pinv H` = (H†H)⁺H† with the spectral pseudoinverse of the Hermitian H†H, and `kerProj H` the matrix of the orthogonal projection onto ker H; reason: Mathlib has no matrix pseudoinverse; for Hermitian H this is the spectral pseudoinverse of §2.1
--   - reading: O(·) / Ω(·) bounds and "absolute constant" → one absolute constant (C > 0, or c > 0 for Ω) chosen before every parameter and before the instance; reason: standard absolute-constant reading of the asymptotic notation (pp. 6-33); never a per-parameter constant
--   - reading: "A controlled implementation of S° uses O(a + 1) extra gates" → ≤ C(b_q + 1) gates and ≤ C clean ancillas for the controlled S°_SB (S° = S°_SB ⊗ I_GD); reason: b_q = a + O(1)
-- source:
--   Gao, Ji, Liu, Simultaneously Query-Optimal Quantum Linear-System Algorithm, arXiv:2609.33686v1, Proposition 4.8, p. 18

import Mathlib
import Definitions.hex_d8.hex_c1.Def_QLSSimOpt_QueryModel
import Definitions.hex_b7.hex_6f.Def_QLSSimOpt_Transducer

set_option autoImplicit false

open QAlgorithms Matrix
open scoped ComplexConjugate

namespace QLSSimOpt

/-- Proposition 4.8 (preparation transducer), arXiv:2609.33686v1, p. 18. Under the upper-bound
normalization with `3s/8 ≤ ŝ ≤ 5s/2` (`s = ‖A⁻¹b‖`), for every Hermitian unitary `U_H` with
`(⟨b₀| ⊗ I)U_H(|b₀⟩ ⊗ I) = H/α_H` and `R_e = 2|e⟩⟨e| − I`: with `τ = ŝ`, `r` of (21), `U = −R_eR_P`,
`q`, `ψ` (p. 18), `ω_{1,q}, ω_{2,q}` of (17) and `ω = q ⊕ ω_{1,q} ⊕ ω_{2,q} ⊕ R_Pq` (22), the transducer
`S` of (25) satisfies `S(e ⊕ ω) = ψ ⊕ ω`, `‖ψ‖ = 1`, `⟨u, ψ⟩` real and `> 1/30` (26);
`L_H = ‖ω_{1,q}‖² + ‖ω_{2,q}‖² < 8κ`, `L_e = ‖R_Pq‖² ≤ κ/(8ŝ) ≤ κ/(3s)`, `W = ‖ω‖² < 9κ` (27).
Moreover a controlled `S°_{SB}` (three label qubits, `bq` signal qubits; `S° = S°_{SB} ⊗ I_GD`) has a
circuit of at most `C(bq + 1)` extra gates with at most `C` clean ancillas. -/
theorem proposition_4_8 :
    (∀ {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] (κ ŝ : ℝ)
        (A : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) (b₀ : β)
        (UH : Matrix (β × (Fin 4 × ι)) (β × (Fin 4 × ι)) ℂ),
        2 ≤ κ → A.IsHermitian → IsUnit A → specNorm A ≤ 1 → specNorm A⁻¹ ≤ κ → ‖b‖ = 1 →
        3 * ‖act A⁻¹ b‖ / 8 ≤ ŝ → ŝ ≤ 5 * ‖act A⁻¹ b‖ / 2 →
        IsHermBlockUnitary b₀ UH ((((alphaH κ)⁻¹ : ℝ) : ℂ) • auxH κ A) →
          let s := ‖act A⁻¹ b‖
          let H := auxH κ A
          let P := kerP κ A
          let e := inputE b
          let Re := reflAbout e
          let r := rParam κ ŝ
          let U := twoReflU Re P
          let q := prepQ r U e
          let ψ := prepPsi r U e
          let ω1 := kernelCat1 (alphaH κ) ŝ b₀ H P UH q
          let ω2 := kernelCat2 (alphaH κ) ŝ b₀ H P UH q
          let z := act (reflProj P) q
          act (prepS κ ŝ b₀ UH Re) (embed8 b₀ e q ω1 ω2 z) = embed8 b₀ ψ q ω1 ω2 z ∧
          ‖ψ‖ = 1 ∧ (inner ℂ (targetU κ A b) ψ).im = 0 ∧
          1 / 30 < (inner ℂ (targetU κ A b) ψ).re ∧
          ‖ω1‖ ^ 2 + ‖ω2‖ ^ 2 < 8 * κ ∧ ‖z‖ ^ 2 ≤ κ / (8 * ŝ) ∧ κ / (8 * ŝ) ≤ κ / (3 * s) ∧
          ‖q‖ ^ 2 + ‖ω1‖ ^ 2 + ‖ω2‖ ^ 2 + ‖z‖ ^ 2 < 9 * κ) ∧
    (∃ C : ℕ, ∀ (bq : ℕ) (κ ŝ : ℝ), 2 ≤ κ → 0 < ŝ →
      ∃ (r : ℕ) (c : OracleCircuit Empty Empty.elim ((1 + (3 + bq)) + r)),
        r ≤ C ∧ c.gates ≤ C * (bq + 1) ∧
          ImplementsClean (c.mat fun o => o.elim) (ctrlMat (prepWorkQ κ ŝ bq))) := by sorry

end QLSSimOpt
