-- Prove2me | Theorems.hex_d7.hex_d7.Thm_HansenPedersen_spectrum_subset_Icc_of_order_bounds_clm
-- name    : HansenPedersen.spectrum_subset_Icc_of_order_bounds_clm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:55:46.634711+00:00
-- url     : https://prove2.me/theorems/d7d78472-f267-55e2-9bdb-dfd0208371b0
-- title:
--   Hansen Pedersen: spectrum subset Icc of order bounds clm
-- statement:
--   For a self-adjoint bounded endomorphism `T` of `K`, the scalar order bounds
--   `α • 1 ≤ T` and
--   `T ≤ β • 1` imply that the real spectrum of `T` is contained in
--   `Set.Icc α β`. The proof applies the spectral order equivalences separately to
--   the lower and upper bounds.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/Core.lean#L40-L53
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/Core.lean#L40-L53

import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_ce.hex_a2.Def_Quantum_TraceInequality_BasicTheorems
import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
set_option autoImplicit true
open HansenPedersen
universe u
open CFC MeasureTheory
open scoped Topology CStarAlgebra
open Filter
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [ContinuousFunctionalCalculus ℝ (L ℋ) IsSelfAdjoint] [Nontrivial (L ℋ)]

theorem HansenPedersen.spectrum_subset_Icc_of_order_bounds_clm
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [ContinuousFunctionalCalculus ℝ (K →L[ℂ] K) IsSelfAdjoint]
    [Nontrivial (K →L[ℂ] K)]
    {T : K →L[ℂ] K} {α β : ℝ} (hT : IsSelfAdjoint T)
    (hlow : (α : ℂ) • (1 : K →L[ℂ] K) ≤ T)
    (hupp : T ≤ (β : ℂ) • (1 : K →L[ℂ] K)) :
    spectrum ℝ T ⊆ Set.Icc α β := by sorry
