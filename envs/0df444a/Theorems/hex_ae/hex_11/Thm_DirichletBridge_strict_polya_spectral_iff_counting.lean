-- Prove2me | Theorems.hex_ae.hex_11.Thm_DirichletBridge_strict_polya_spectral_iff_counting
-- name    : DirichletBridge.strict_polya_spectral_iff_counting
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:36:47.897004+00:00
-- url     : https://prove2.me/theorems/ae113eb9-7682-5b3b-8d7e-d789c2e6c8ba
-- title:
--   Dirichlet Bridge: strict polya spectral iff counting
-- statement:
--   The Dirichlet Bridge construction uses the strict polya spectral iff counting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6578-L6593
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6578-L6593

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

theorem DirichletBridge.strict_polya_spectral_iff_counting (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (hsc : SimplyConnectedSpace Ω) :
    (∀ j, 1 ≤ j → 4 * π * j < (volume Ω).toReal * spectralDirichletEigenvalue Ω hbdd j) ↔
    (∀ E, 0 < E →
      (spectralDirichletCountingFunction Ω hbdd E : ℝ) < (volume Ω).toReal * E / (4 * π)) := by sorry
