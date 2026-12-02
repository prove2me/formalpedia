-- Prove2me | Theorems.hex_96.hex_fa.Thm_UnitaryProducts_PaperProof_unitary_products_series_bound
-- name    : UnitaryProducts.PaperProof.unitary_products_series_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:50:51.432382+00:00
-- url     : https://prove2.me/theorems/96fac320-7374-564b-b0ce-253c688925ff
-- title:
--   Paper Proof: unitary products series bound
-- statement:
--   The operator-series comparison with hypotheses on the Hamiltonian.
--   Use its least eigenvalue to obtain the arc, then the unique logarithm of Lemma A.2
--   is the given Hamiltonian. The arc-coordinate proof uses the stated jump integral,
--   the C² jump bound in Theorem 4.6, and Theorem 4.2.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CorProducts.lean#L162-L202
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CorProducts.lean#L162-L202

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

theorem UnitaryProducts.PaperProof.unitary_products_series_bound [NeZero d] (T : ℕ) (hT : 0 < T)
    (H : ℝ → 𝕄) (hH : IsTimeDepHamiltonian H)
    {w : ℝ} (hw : w < 2 * π) (hcH : ContDiffOn ℝ 2 H (Icc (0 : ℝ) 1))
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q,
      |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w) :
    let W := fun s ↦ evol (H s) 1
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
