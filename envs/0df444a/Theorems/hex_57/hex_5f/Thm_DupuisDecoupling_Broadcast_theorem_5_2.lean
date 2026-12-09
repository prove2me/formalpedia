-- Prove2me | Theorems.hex_57.hex_5f.Thm_DupuisDecoupling_Broadcast_theorem_5_2
-- name    : DupuisDecoupling.Broadcast.theorem_5_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T12:52:38.405536+00:00
-- url     : https://prove2.me/theorems/575f1ebb-e741-5009-a3e2-c2a76a9f1f85
-- title:
--   Theorem 5.2 — one-shot broadcast coding: error ≤ 4√(2√δ_enc+δ₁)+2√(2√δ_enc+δ₂) with smooth-entropy δ's
-- statement:
--   For every quantum broadcast channel $\mathcal N^{A'\to C_1C_2}$ with Stinespring extension $U_{\mathcal N}^{A'\to C_1C_2E}$, all pure states $\psi_1^{A_1B_1R_1}$, $\psi_2^{A_2B_2R_2}$, $\sigma^{A_1''A_2''A'D}$ and every $\varepsilon>0$, there exist an encoding map $\mathcal E^{A_1A_2\to A'}$ and decoding maps $\mathcal D_1^{C_1B_1\to A_1B_1}$, $\mathcal D_2^{C_2B_2\to A_2B_2}$, all CPTP, such that
--   $$\big\|((\mathcal D_1\otimes\mathcal D_2)\circ\mathcal N\circ\mathcal E)(\psi_1\otimes\psi_2)-\psi_1\otimes\psi_2\big\|_1\le4\sqrt{2\sqrt{\delta_{\rm enc}}+\delta_1}+2\sqrt{2\sqrt{\delta_{\rm enc}}+\delta_2},$$
--   where
--   $\delta_{\rm enc}=4\cdot2^{\frac12H^\varepsilon_{\max}(A_1)_{\psi_1}-\frac12H^{\varepsilon^2/20}_{\min}(A_1''|A_2'')_\sigma}+5\cdot2^{\frac12H^\varepsilon_{\max}(A_2)_{\psi_2}-\frac12H^\varepsilon_{\min}(A_2'')_\sigma}+72\varepsilon$,
--   $\delta_1=4\cdot2^{-\frac12H^{\varepsilon^2/20}_{\min}(A_1''|EDA_2''C_2)_{U_{\mathcal N}\cdot\sigma}-\frac12H^\varepsilon_{\min}(A_1|R_1)_{\psi_1}}+32\varepsilon$ and
--   $\delta_2=5\cdot2^{-\frac12H^{\varepsilon^2/16}_{\min}(A_2''|EDA_1''C_1)_{U_{\mathcal N}\cdot\sigma}-\frac12H^\varepsilon_{\min}(A_2|R_2)_{\psi_2}}+40\varepsilon$.
--   The identity acts on $R_1R_2$ (and on $B_1B_2$ until decoding). Entropies are those of Definitions 2.10–2.15 (base 2, plain-fidelity smoothing ball).
--
--   **Formalization Note** The inequality is stated in $[0,\infty]$: the left side is the (finite) trace norm, $2^{-\infty}=0$, and square roots are $x^{1/2}$. The exponents never take the value $+\infty$ (smooth min-entropies are $>-\infty$, smooth max-entropies are $<+\infty$), so no $\infty-\infty$ arises.
--
--   Differences from the source:
--   - encoding: complex finite-dimensional Hilbert spaces A, B, … (p. 6), pure states |ψ⟩, operators in L(A) → finite types with their computational bases; pure states as unit vectors of EuclideanSpace ℂ over the product of the system types; operators as complex matrices; tensor factors listed in a fixed (regrouped) order; reason: every finite-dimensional Hilbert space is isometric to ℂ^d; the trace norm and the entropies are invariant under the regrouping of tensor factors; same instances
--   - encoding: N with Stinespring extension U_N^{A′→C₁C₂E} → an isometry U (U†U = 𝟙) with N(X) = Tr_E(U X U†) for every X, as hypothesis IsStinespring N U; no separate CPTP hypothesis on N; reason: such an N is exactly a CPTP map with the given dilation; a separate IsChannel N would be implied (trap 36); same instances
--   - generalization: there exists an encoding superoperator E and decoding superoperators D₁, D₂ (superoperator = CP map, p. 7) → there exist CPTP E, D₁, D₂ (IsChannel); reason: a stronger conclusion: CPTP maps are superoperators, so the Lean statement implies the printed one; the proof's encoder is an isometry W^{A₁A₂→A′D} followed by discarding D and its decoders come from Uhlmann isometries followed by partial traces, all CPTP, and Theorem 5.3's proof needs CPTP codes
--   - reading: δ₁ ⩽ 4·2^{…}+32ε, δ₂ ⩽ 5·2^{…}+40ε → δ₁ and δ₂ equal to the printed right-hand sides; reason: the error bound is increasing in δ₁, δ₂, so the bound with the right-hand sides is the strongest form of the printed statement
--   - encoding: unconditional H^ε_max(A_i)_{ψ_i}, H^ε_min(A″₂)_σ → the conditional entropies with a one-dimensional conditioning system (onUnit); reason: same values
--   - encoding: real-valued smooth entropies, max/min over the ball, 2^x, √x → EReal-valued entropies (H_min(0) = +∞, H_max(0) = −∞), sSup/sInf over the ball, LeftoverQKD.twoPow : EReal → ℝ≥0∞, and x^{1/2} in ℝ≥0∞; reason: agrees with the printed quantities whenever they are finite; the degenerate values occur only at the zero operator in the ball (ε ≥ 1)
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Theorem 5.2, p. 73

import Mathlib
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_58.hex_7a.Def_LeftoverQKD_Basic
import Definitions.hex_29.hex_ca.Def_DupuisDecoupling_Broadcast_Entropies
import Definitions.hex_38.hex_6b.Def_DupuisDecoupling_Broadcast_Codes

noncomputable section

open scoped Matrix ComplexConjugate ENNReal ComplexOrder

namespace DupuisDecoupling.Broadcast

open QAlgorithms

/-- **Theorem 5.2** (one-shot broadcast coding), Dupuis, *The decoupling approach to quantum
information theory*, arXiv:1004.1641v1, pp. 73–74. For every broadcast channel
`N^{A′→C₁C₂}` with Stinespring extension `U_N^{A′→C₁C₂E}` (so `N` is CPTP), all pure states
`ψ₁^{A₁B₁R₁}`, `ψ₂^{A₂B₂R₂}`, `σ^{A″₁A″₂A′D}` and every `ε > 0`, there are an encoder
`E^{A₁A₂→A′}` and decoders `D₁^{C₁B₁→A₁B₁}`, `D₂^{C₂B₂→A₂B₂}` (all CPTP) with
`‖((D₁ ⊗ D₂) ∘ N ∘ E)(ψ₁ ⊗ ψ₂) − ψ₁ ⊗ ψ₂‖₁ ≤ 4√(2√δ_enc + δ₁) + 2√(2√δ_enc + δ₂)`, where
`δ_enc = 4·2^{½H^ε_max(A₁)_{ψ₁} − ½H^{ε²/20}_min(A″₁|A″₂)_σ} + 5·2^{½H^ε_max(A₂)_{ψ₂} − ½H^ε_min(A″₂)_σ} + 72ε`,
`δ₁ = 4·2^{−½H^{ε²/20}_min(A″₁|EDA″₂C₂)_{U_N·σ} − ½H^ε_min(A₁|R₁)_{ψ₁}} + 32ε` and
`δ₂ = 5·2^{−½H^{ε²/16}_min(A″₂|EDA″₁C₁)_{U_N·σ} − ½H^ε_min(A₂|R₂)_{ψ₂}} + 40ε`.
The bound is stated in `ℝ≥0∞` with `2^{−∞} = 0` (`LeftoverQKD.twoPow`). -/
theorem theorem_5_2 {A' C1 C2 E A1 B1 R1 A2 B2 R2 A1'' A2'' D : Type}
    [Fintype A'] [DecidableEq A'] [Fintype C1] [DecidableEq C1] [Fintype C2] [DecidableEq C2]
    [Fintype E] [DecidableEq E] [Fintype A1] [DecidableEq A1] [Fintype B1] [DecidableEq B1]
    [Fintype R1] [DecidableEq R1] [Fintype A2] [DecidableEq A2] [Fintype B2] [DecidableEq B2]
    [Fintype R2] [DecidableEq R2] [Fintype A1''] [DecidableEq A1''] [Fintype A2'']
    [DecidableEq A2''] [Fintype D] [DecidableEq D]
    (N : Superop A' (C1 × C2))
    (U : Matrix ((C1 × C2) × E) A' ℂ) (hU : IsStinespring N U)
    (ψ1 : EuclideanSpace ℂ ((A1 × B1) × R1)) (hψ1 : ‖ψ1‖ = 1)
    (ψ2 : EuclideanSpace ℂ ((A2 × B2) × R2)) (hψ2 : ‖ψ2‖ = 1)
    (σ : EuclideanSpace ℂ (((A1'' × A2'') × A') × D)) (hσ : ‖σ‖ = 1)
    (ε : ℝ) (hε : 0 < ε) :
    let τ := stineApply U σ
    -- ψ₁^{A₁}, ψ₁^{A₁R₁}, ψ₂^{A₂}, ψ₂^{A₂R₂}
    let ψ1A := margVec (fun (a : A1) (k : B1 × R1) => ((a, k.1), k.2)) ψ1
    let ψ1AR := margVec (fun (x : A1 × R1) (b : B1) => ((x.1, b), x.2)) ψ1
    let ψ2A := margVec (fun (a : A2) (k : B2 × R2) => ((a, k.1), k.2)) ψ2
    let ψ2AR := margVec (fun (x : A2 × R2) (b : B2) => ((x.1, b), x.2)) ψ2
    -- σ^{A″₁A″₂}, σ^{A″₂}
    let σ12 := margVec (fun (x : A1'' × A2'') (k : A' × D) => ((x, k.1), k.2)) σ
    let σ2 := margVec (fun (a : A2'') (k : (A1'' × A') × D) => (((k.1.1, a), k.1.2), k.2)) σ
    -- (U_N·σ)^{A″₁(EDA″₂C₂)}, (U_N·σ)^{A″₂(EDA″₁C₁)}
    let τ1 := margVec (fun (x : A1'' × (((E × D) × A2'') × C2)) (c : C1) =>
      (((x.1, x.2.1.2), ((c, x.2.2), x.2.1.1.1)), x.2.1.1.2)) τ
    let τ2 := margVec (fun (x : A2'' × (((E × D) × A1'') × C1)) (c : C2) =>
      (((x.2.1.2, x.1), ((x.2.2, c), x.2.1.1.1)), x.2.1.1.2)) τ
    let δenc : ℝ≥0∞ :=
      4 * LeftoverQKD.twoPow (half (smoothHmax ε (onUnit ψ1A)) - half (smoothHmin (ε ^ 2 / 20) σ12)) +
      5 * LeftoverQKD.twoPow (half (smoothHmax ε (onUnit ψ2A)) - half (smoothHmin ε (onUnit σ2))) +
      ENNReal.ofReal (72 * ε)
    let δ1 : ℝ≥0∞ :=
      4 * LeftoverQKD.twoPow (-half (smoothHmin (ε ^ 2 / 20) τ1) - half (smoothHmin ε ψ1AR)) +
      ENNReal.ofReal (32 * ε)
    let δ2 : ℝ≥0∞ :=
      5 * LeftoverQKD.twoPow (-half (smoothHmin (ε ^ 2 / 16) τ2) - half (smoothHmin ε ψ2AR)) +
      ENNReal.ofReal (40 * ε)
    ∃ (enc : Superop (A1 × A2) A') (dec1 : Superop (C1 × B1) (A1 × B1))
      (dec2 : Superop (C2 × B2) (A2 × B2)),
      IsChannel enc ∧ IsChannel dec1 ∧ IsChannel dec2 ∧
      ENNReal.ofReal (traceNorm (codeOutput enc N dec1 dec2 (oneShotInput ψ1 ψ2) -
          pureDensity (oneShotTarget ψ1 ψ2))) ≤
        4 * (2 * δenc ^ ((1 : ℝ) / 2) + δ1) ^ ((1 : ℝ) / 2) +
          2 * (2 * δenc ^ ((1 : ℝ) / 2) + δ2) ^ ((1 : ℝ) / 2) := by sorry

end DupuisDecoupling.Broadcast

end
