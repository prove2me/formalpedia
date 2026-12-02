-- Prove2me | Theorems.hex_ae.hex_6c.Thm_UnitaryProducts_PaperProof_ex_crossings
-- name    : UnitaryProducts.PaperProof.ex_crossings
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:32:37.326253+00:00
-- url     : https://prove2.me/theorems/ae6c0b4f-5f1d-5133-88f7-756c6be0d989
-- title:
--   Paper Proof: ex crossings
-- statement:
--   **Example 5.3** (`ex:crossings`): a continuous spectral projector through
--   one crossing transfers the assumed continuous leakage limit to the discrete
--   product. The proof derives endpoint commutation by continuity, applies
--   Proposition 2.4 with endpoint half-step phases, then (4.6) with one coefficient
--   independent of `T`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/Crossings.lean#L138-L173
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/Crossings.lean#L138-L173

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_b2.hex_62.Def_UnitaryProducts_PaperProof_Crossings
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology
open Set Real Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.ex_crossings [NeZero d] (H Hd P : ℝ → 𝕄) (U : ℕ → ℝ → 𝕄)
    (hH : IsTimeDepHamiltonian H) {L w : ℝ}
    (hder : HasLipschitzDerivative H Hd L) (hw : w < 2 * π)
    (hwidth : ∀ T : ℕ, 0 < T → HasSampleWidth H T w)
    (hU : ∀ T : ℕ, 0 < T → IsEvolution (fun t ↦ H (t / T)) (U T) 0 T)
    (hcP : ContinuousOn P (Icc (0 : ℝ) 1)) (s₀ : ℝ)
    (hP : ∀ s, ∀ hs : s ∈ Icc (0 : ℝ) 1, s ≠ s₀ →
      ∃ μ : ℝ, P s = specProj (hH s hs) {μ})
    (hcontinuous : Tendsto (fun T : ℕ ↦ ‖(1 - P 1) * U T T * P 0‖)
      atTop (𝓝 0)) :
    Tendsto (fun T : ℕ ↦ ‖(1 - P 1) * (unitProduct H T).1 * P 0‖)
      atTop (𝓝 0) := by sorry
