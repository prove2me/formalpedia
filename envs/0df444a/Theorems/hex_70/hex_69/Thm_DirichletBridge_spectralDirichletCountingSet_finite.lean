-- Prove2me | Theorems.hex_70.hex_69.Thm_DirichletBridge_spectralDirichletCountingSet_finite
-- name    : DirichletBridge.spectralDirichletCountingSet_finite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:09:46.638977+00:00
-- url     : https://prove2.me/theorems/70698e33-1539-5f26-b9b7-5234fc2a946d
-- title:
--   Dirichlet Bridge: spectral Dirichlet Counting Set finite
-- statement:
--   The Dirichlet Bridge construction uses the spectral Dirichlet Counting Set finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6561-L6567
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6561-L6567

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
open DirichletBridge
open MeasureTheory Set Real
open scoped InnerProductSpace

theorem DirichletBridge.spectralDirichletCountingSet_finite (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (hsc : SimplyConnectedSpace Ω) (E : ℝ) :
    (countingSet (spectralDirichletEigenvalue Ω hbdd) E).Finite := by sorry
