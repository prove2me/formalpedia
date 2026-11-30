-- Prove2me | Theorems.hex_ac.hex_2e.Thm_DirichletBridge_complexCoreFunction_fderiv
-- name    : DirichletBridge.complexCoreFunction_fderiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:11:11.219629+00:00
-- url     : https://prove2.me/theorems/ac2ee0cb-21ce-51e3-9b91-0d38c8ae003f
-- title:
--   Dirichlet Bridge: complex Core Function fderiv
-- statement:
--   The Dirichlet Bridge construction uses the complex Core Function fderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7806-L7825
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7806-L7825

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open DirichletBridge
open MeasureTheory Set Topology
open scoped InnerProductSpace

theorem DirichletBridge.complexCoreFunction_fderiv (Ω : Set ℂ) (p : ComplexSmoothCorePair Ω) (z d : ℂ) :
    fderiv ℝ (complexCoreFunction Ω p) z d =
      (fderiv ℝ (p.1 : ℂ → ℝ) z d : ℂ) +
        Complex.I * (fderiv ℝ (p.2 : ℂ → ℝ) z d : ℂ) := by sorry
