-- Prove2me | Theorems.hex_81.hex_48.Thm_Auto_nrm2_bigU_le
-- name    : Auto.nrm2_bigU_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:47:21.618714+00:00
-- url     : https://prove2.me/theorems/8148fc69-a123-5430-952d-ca78c58de912
-- title:
--   Auto: nrm2 big U le
-- statement:
--   **Lemma 4.2**: `‖U_s‖₂ ≤ 2 ‖𝓕⁻ψ‖_{L¹(ℝ)} ‖S‖₄²`, with a constant independent of the
--   scale `s` and of the number of caps.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1346-L1450
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1346-L1450

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open scoped ComplexConjugate
variable {α : Type*} [MeasurableSpace α]

theorem Auto.nrm2_bigU_le {M : ℕ} {μ : MeasureTheory.Measure α} {f : Fin M → α → ℂ}
    (hf : OrderedSuperorthogonal μ f) (h29 : ExtraCancellation μ f) (s : ℕ) :
    nrm2 μ (fun x ↦ ‖bigU f s x‖) ≤ 2 * psiL1 * nrmS μ f ^ 2 := by sorry
