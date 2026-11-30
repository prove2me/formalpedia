-- Prove2me | Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
-- name    : IsHelmholtzOn.mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:32:18.696754+00:00
-- url     : https://prove2.me/theorems/b6aad3f2-1d2b-5118-8407-7a29f4930a92
-- title:
--   Is Helmholtz On: mono
-- statement:
--   The Is Helmholtz On construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1325-L1327
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1325-L1327

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem IsHelmholtzOn.mono {k : ℝ} {φ : ℂ → ℂ} {Ω Ω' : Set ℂ} (h : IsHelmholtzOn k φ Ω)
    (hΩ : Ω' ⊆ Ω) : IsHelmholtzOn k φ Ω' := by sorry
