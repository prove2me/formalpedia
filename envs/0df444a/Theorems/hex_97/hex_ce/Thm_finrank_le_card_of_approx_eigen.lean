-- Prove2me | Theorems.hex_97.hex_ce.Thm_finrank_le_card_of_approx_eigen
-- name    : finrank_le_card_of_approx_eigen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:25:08.21813+00:00
-- url     : https://prove2.me/theorems/97ce9f54-0688-5595-915b-47163cad9c10
-- title:
--   finrank le card of approx eigen: finrank le card of approx eigen
-- statement:
--   If `‖(W - c) y‖ ≤ ε ‖y‖` on a subspace `Y`, then `W` has at least `dim Y` eigenvalues within
--   `ε` of `c` (counted in an orthonormal eigenbasis).
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L5423-L5492
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L5423-L5492

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set Complex
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

theorem finrank_le_card_of_approx_eigen {n : ℕ} (hn : finrank ℂ F = n)
    (e : OrthonormalBasis (Fin n) ℂ F) (W : F →L[ℂ] F) (z : Fin n → ℂ)
    (he : ∀ k, W (e k) = z k • e k) (c : ℂ) {ε : ℝ} (Y : Submodule ℂ F)
    (hY : ∀ y ∈ Y, ‖(W - c • 1) y‖ ≤ ε * ‖y‖) :
    finrank ℂ Y ≤ (Finset.univ.filter fun k => ‖z k - c‖ ≤ ε).card := by sorry
