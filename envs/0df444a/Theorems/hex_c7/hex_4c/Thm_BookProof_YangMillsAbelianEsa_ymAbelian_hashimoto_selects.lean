-- Prove2me | Theorems.hex_c7.hex_4c.Thm_BookProof_YangMillsAbelianEsa_ymAbelian_hashimoto_selects
-- name    : BookProof.YangMillsAbelianEsa.ymAbelian_hashimoto_selects
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-05T19:46:55.564406+00:00
-- url     : https://prove2.me/theorems/c74c94a5-ca21-4cd8-a6a8-781b27196c3f
-- title:
--   `BookProof.YangMillsAbelianEsa.ymAbelian_hashimoto_selects` (b : HilbertBasis ℕ ℂ (L2d 99)) (γ : ℕ → ℂ) (hγ : ∀ j, (γ j).im ≠ 0) : ∃ (Dom : Submodule ℂ (L2d 99)) (A : Dom...
-- statement:
--   Prove the following Lean 4 theorem from `ChapterYangMillsAbelianEsa`.
--
--   `BookProof.YangMillsAbelianEsa.ymAbelian_hashimoto_selects` (b : HilbertBasis ℕ ℂ (L2d 99)) (γ : ℕ → ℂ) (hγ : ∀ j, (γ j).im ≠ 0) : ∃ (Dom : Submodule ℂ (L2d 99)) (A : Dom →ₗ[ℂ] L2d 99) (X : ℕ → L2d 99 →L[ℂ] L2d 99), IsSelfAdjointExtension (ymHamiltonian (coreRepPoly 99) 0) A ∧ (∀ j, IsShiftInvertC A (γ j) (X j)) ∧ (∀ j, ‖X j‖ ≤ |(γ j).im|⁻¹) ∧ (∀ j, Dom = LinearMap.range ((X j : L2d 99 →ₗ[ℂ] L2d 99))) ∧ (∀ j k u, X j u - X k u = (γ k - γ j) • X j (X k u)) ∧ (∀ j k, X j ∘L X k = X k ∘L X j) ∧ (∀ j m, X j ∘L (ContinuousLinearMap.id ℂ (L2d 99) - (γ m - γ j) • X m) = X m) ∧ (∀ m v k, sirkDen (X m) (fun i => γ m - γ i) k (rkVec X v k) = (X m ^ k) v) ∧ (∀ j u, Filter.Tendsto (fun n : ℕ => galerkinCompression (X j) b n u) Filter.atTop (nhds (X j u))) ∧ (∀ j (Dom' : Submodule ℂ (L2d 99)) (A' : Dom' →ₗ[ℂ] L2d 99), IsShiftInvertC A' (γ j) (X j) → Dom' = Dom ∧ ∀ (x : L2d 99) (hx : x ∈ Dom) (hx' : x ∈ Dom'), A' ⟨x, hx'⟩ = A ⟨x, hx⟩)
--
--   Formalization note: Lean 4 identifier `BookProof.YangMillsAbelianEsa.ymAbelian_hashimoto_selects`.

-- Generated from ChapterYangMillsAbelianEsa.lean — theorem BookProof.YangMillsAbelianEsa.ymAbelian_hashimoto_selects
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_dd.hex_1e.Def_ChapterHermiteRelativeBound
import Definitions.hex_7f.hex_85.Def_ChapterFullQuadraticEsa
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Mathlib
import Definitions.hex_55.hex_56.Def_ChapterYangMillsAbelianEsa
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_33.hex_c4.Def_ChapterHashimotoComplexShifts
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
import Definitions.hex_55.hex_56.Def_ChapterYangMillsAbelianEsa
open BookProof.EsaClosure
open BookProof.HashimotoShiftInvert
open BookProof.HermiteGalerkin
open BookProof.HermiteProductCore
open BookProof.YangMillsHermite
open BookProof.YangMillsAbelianEsa



open Finset MvPolynomial
open BookProof.HermiteProductCore BookProof.YangMillsHermite
open BookProof.FarisLavine
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HermiteRelative
open BookProof.FullQuadratic
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent
open BookProof.HashimotoShiftInvert BookProof.HermiteGalerkin BookProof.YangMillsFriedrichs

noncomputable section

theorem BookProof.YangMillsAbelianEsa.ymAbelian_hashimoto_selects (b : HilbertBasis ℕ ℂ (L2d 99)) (γ : ℕ → ℂ)
    (hγ : ∀ j, (γ j).im ≠ 0) :
    ∃ (Dom : Submodule ℂ (L2d 99)) (A : Dom →ₗ[ℂ] L2d 99) (X : ℕ → L2d 99 →L[ℂ] L2d 99),
      IsSelfAdjointExtension (ymHamiltonian (coreRepPoly 99) 0) A ∧
      (∀ j, IsShiftInvertC A (γ j) (X j)) ∧
      (∀ j, ‖X j‖ ≤ |(γ j).im|⁻¹) ∧
      (∀ j, Dom = LinearMap.range ((X j : L2d 99 →ₗ[ℂ] L2d 99))) ∧
      (∀ j k u, X j u - X k u = (γ k - γ j) • X j (X k u)) ∧
      (∀ j k, X j ∘L X k = X k ∘L X j) ∧
      (∀ j m, X j ∘L (ContinuousLinearMap.id ℂ (L2d 99) - (γ m - γ j) • X m) = X m) ∧
      (∀ m v k, sirkDen (X m) (fun i => γ m - γ i) k (rkVec X v k) = (X m ^ k) v) ∧
      (∀ j u, Filter.Tendsto (fun n : ℕ => galerkinCompression (X j) b n u) Filter.atTop
        (nhds (X j u))) ∧
      (∀ j (Dom' : Submodule ℂ (L2d 99)) (A' : Dom' →ₗ[ℂ] L2d 99),
        IsShiftInvertC A' (γ j) (X j) →
        Dom' = Dom ∧ ∀ (x : L2d 99) (hx : x ∈ Dom) (hx' : x ∈ Dom'),
          A' ⟨x, hx'⟩ = A ⟨x, hx⟩) := by sorry
