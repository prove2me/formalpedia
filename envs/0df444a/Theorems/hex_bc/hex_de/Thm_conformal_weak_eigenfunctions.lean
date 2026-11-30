-- Prove2me | Theorems.hex_bc.hex_de.Thm_conformal_weak_eigenfunctions
-- name    : conformal_weak_eigenfunctions
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:29:02.330335+00:00
-- url     : https://prove2.me/theorems/bcde2f20-d125-5351-b4fe-0806c7a23d6d
-- title:
--   conformal weak eigenfunctions: conformal weak eigenfunctions
-- statement:
--   **Weak Dirichlet eigenfunctions on conformal disks.**
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1317-L1437
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1317-L1437

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
variable {R0 : ℝ} {G : ℂ → ℂ}

theorem conformal_weak_eigenfunctions (hR0 : 1 < R0) (hG : DifferentiableOn ℂ G (ball 0 R0))
    (hinj : InjOn G (ball 0 R0)) {k : ℝ} (hk : 0 < k) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, 1 ≤ j ∧ dirichletEigenvalue (G '' ball 0 1) j = ENNReal.ofReal (k ^ 2)) :
    ∃ u : Fin J.card → ℂ → ℝ, (∀ i, MemLp (u i) 2 (volume.restrict (G '' ball 0 1))) ∧
      (∀ i, WeakDirichletHelmholtz G 1 k (u i)) ∧
      ∀ c : Fin J.card → ℝ,
        (fun z => ∑ i, c i * u i z) =ᵐ[volume.restrict (G '' ball 0 1)] 0 → c = 0 := by sorry
