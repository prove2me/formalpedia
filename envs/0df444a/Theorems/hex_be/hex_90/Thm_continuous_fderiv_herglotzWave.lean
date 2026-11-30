-- Prove2me | Theorems.hex_be.hex_90.Thm_continuous_fderiv_herglotzWave
-- name    : continuous_fderiv_herglotzWave
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:05:37.606183+00:00
-- url     : https://prove2.me/theorems/be909468-3642-557c-a446-fc9890161021
-- title:
--   continuous fderiv herglotz Wave: continuous fderiv herglotz Wave
-- statement:
--   The continuous fderiv herglotz Wave construction uses the continuous fderiv herglotz Wave property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2172-L2181
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2172-L2181

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem continuous_fderiv_herglotzWave (k : ℝ) (a : CircFun) :
    Continuous (fun p : ℂ × ℂ => fderiv ℝ (herglotzWave k a) p.1 p.2) := by sorry
