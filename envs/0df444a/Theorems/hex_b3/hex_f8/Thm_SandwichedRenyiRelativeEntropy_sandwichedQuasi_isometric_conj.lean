-- Prove2me | Theorems.hex_b3.hex_f8.Thm_SandwichedRenyiRelativeEntropy_sandwichedQuasi_isometric_conj
-- name    : SandwichedRenyiRelativeEntropy.sandwichedQuasi_isometric_conj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:32:34.293284+00:00
-- url     : https://prove2.me/theorems/b3f8734d-4894-5148-af30-64f0dbd5c421
-- title:
--   Sandwiched Renyi Relative Entropy: sandwiched Quasi isometric conj
-- statement:
--   **Isometric invariance of sandwichedQuasi** (valid for all `α > 0`, `α ≠ 1`).
--
--       For an isometry `V : ℋ →ₗ[ℂ] ℋ'` with `V*V = I` and `ρ, σ ≥ 0`,
--       `sandwichedQuasi α (V ρ V*) (V σ V*) = sandwichedQuasi α ρ σ`.
--
--       **No convention obstruction in finite dimensions.** Even for `α > 1`, where
--       `β = (1 − α) / (2 α) < 0`, the identity still holds: `CFC.rpow (V σ V*) β`
--       does *not* collapse to `0`. The function `x ↦ x ^ β` is discontinuous at `0`
--       on `ℝ`, but the *quasispectrum* of `V σ V*` is finite (so `0` is an isolated
--       point), hence `x ↦ x ^ β` is `ContinuousOn` it and the non-unital ⋆-hom
--       naturality `NonUnitalStarAlgHomClass.map_cfcₙ` — which requires only
--       `ContinuousOn` over the quasispectrum, not global continuity — applies. The
--       result is the support-restricted `V σ^β V*`, exactly as in the `α < 1` case.
--
--   Source: arXiv:1306.5358v3, chapter-level reference (no numbered correspondence).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/QuasiJensen/Cone.lean#L205-L238
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/QuasiJensen/Cone.lean#L205-L238

import Definitions.hex_38.hex_5a.Def_Quantum_QuantumEntropy_Common_PositiveDefinitePerturbation
import Definitions.hex_73.hex_08.Def_Quantum_QuantumEntropy_Common_OperatorScalarTower
import Definitions.hex_8d.hex_58.Def_Quantum_QuantumEntropy_SandwichedRenyiRelativeEntropy
import Definitions.hex_b7.hex_8d.Def_Quantum_QuantumEntropy_HaarUnitaryMeasureCore
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
import Definitions.hex_d2.hex_5e.Def_Quantum_QuantumEntropy_SandwichedRenyi_QuasiJensen_Cone
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel MeasureTheory TensorProduct
open GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
universe u

theorem SandwichedRenyiRelativeEntropy.sandwichedQuasi_isometric_conj
    {ℋ ℋ' : Type u} [Qudit ℋ] [Qudit ℋ']
    (V : ℋ →ₗ[ℂ] ℋ')
    (hV : (LinearMap.adjoint V).comp V = (1 : L ℋ))
    {α : ℝ} (hα0 : 0 < α) (hα_ne1 : α ≠ 1)
    {ρ σ : L ℋ} (hρ : (0 : L ℋ) ≤ ρ) (hσ : (0 : L ℋ) ≤ σ) :
    sandwichedQuasi α ((V.comp ρ).comp (LinearMap.adjoint V))
        ((V.comp σ).comp (LinearMap.adjoint V)) =
      sandwichedQuasi α ρ σ := by sorry
