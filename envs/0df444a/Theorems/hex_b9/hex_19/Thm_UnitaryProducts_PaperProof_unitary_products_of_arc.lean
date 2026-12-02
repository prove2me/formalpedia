-- Prove2me | Theorems.hex_b9.hex_19.Thm_UnitaryProducts_PaperProof_unitary_products_of_arc
-- name    : UnitaryProducts.PaperProof.unitary_products_of_arc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:50:37.62205+00:00
-- url     : https://prove2.me/theorems/b9194459-5e37-5a2a-ba43-ebb7698e3b20
-- title:
--   Paper Proof: unitary products of arc
-- statement:
--   The arc-coordinate auxiliary for **Theorem 4.6** (`cor:walks`): use the logarithm of Lemma A.2,
--   the C² jump bound in Theorem 4.6, and Theorem 4.2. Collect the three
--   coefficients and retain their Appendix B equivalents as the empty arc shrinks.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CorProducts.lean#L84-L125
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CorProducts.lean#L84-L125

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_5d.hex_ce.Def_UnitaryProducts_PaperProof_UnifiedProducts
public import Definitions.hex_d7.hex_0a.Def_UnitaryProducts_Spectral_TrackedCircularBand
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory
open UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
set_option maxHeartbeats 1200000

theorem UnitaryProducts.PaperProof.unitary_products_of_arc [NeZero d] (T : ℕ) (hT : 0 < T) :
    ∀ (a : ℝ → ℝ) (θ : ℝ)
    (_hθ : 0 < θ) (_hθmax : θ ≤ 2 * π) (W : ℝ → 𝕄)
    (_ha : ContinuousOn a (Icc (0 : ℝ) 1)) (_hunit : (walk W 1).1)
    (_harc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ spectrum ℂ (W s),
      ∃ α ∈ Icc (a s) (a s + (2 * π - θ)), z = Complex.exp (-I * (α : ℂ)))
    (_hc : ContDiffOn ℝ 2 W (Icc (0 : ℝ) 1))
    (H : ℝ → 𝕄) (hH : IsTimeDepHamiltonian H)
    (_hlog : ∀ s ∈ Icc (0 : ℝ) 1, evol (H s) 1 = W s)
    (_hwindow : ∀ s (hs : s ∈ Icc (0 : ℝ) 1),
      ∀ i, (hH s hs).eigenvalues i ∈ Icc (a s) (a s + (2 * π - θ))),
    let w : ℝ := 2 * π - θ
    let Wd := derivWithin W (Icc (0 : ℝ) 1)
    let Wdd := derivWithin Wd (Icc (0 : ℝ) 1)
    let c₀ : ℝ := cellConstant w
    let κ : ℝ := if w = 0 then 1 else (w / 2) / Real.sin (w / 2)
    let c₂ : ℝ := (1 / 24 + frameBound w) / Real.cos (w / 4) ^ 2 +
      (c₀ / 4 + 1 / 64) * κ ^ 2 + 2 * frameLip w * κ +
      (frameBound w - frameBound 0) * κ ^ 2
    (∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / T)) U 0 T →
        let V := evol (H 1) (1 / 2) * (walk W T).2 * evol (H 0) (-(1 / 2))
        ‖V - U T‖ ≤
          (1 / T) * (c₀ * κ * (‖Wd 0‖ + ‖Wd 1‖) +
            (1 / 24 + frameBound w) * κ * unitSupNorm Wdd + c₂ * unitSupNorm Wd ^ 2)) ∧
    Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun δ ↦ cellConstant (2 * π - δ) * walkLogSlope (2 * π - δ)) (fun δ ↦ 1 / δ ^ 2) ∧
    Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun δ ↦ (1 / 24 + frameBound (2 * π - δ)) * walkLogSlope (2 * π - δ))
      (fun δ ↦ 1 / δ ^ 2) ∧
    Asymptotics.IsEquivalent (𝓝[>] 0) (fun δ ↦ walk_square (2 * π - δ))
      (fun δ ↦ (8 / π + 5 * π / 2 + 2) / δ ^ 3) := by sorry
