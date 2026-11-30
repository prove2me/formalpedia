-- Prove2me | Theorems.hex_6a.hex_60.Thm_IsHelmholtzOn_const_smul
-- name    : IsHelmholtzOn.const_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:50:45.84263+00:00
-- url     : https://prove2.me/theorems/6a607b54-db37-53a9-9e6d-3766b5f2efee
-- title:
--   Is Helmholtz On: const smul
-- statement:
--   The Is Helmholtz On construction uses the const smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4641-L4647
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4641-L4647

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology

theorem IsHelmholtzOn.const_smul {k : ℝ} {ψ : ℂ → ℂ} (hψ : IsHelmholtzOn k ψ univ) (c : ℂ) :
    IsHelmholtzOn k (c • ψ) univ := by sorry
