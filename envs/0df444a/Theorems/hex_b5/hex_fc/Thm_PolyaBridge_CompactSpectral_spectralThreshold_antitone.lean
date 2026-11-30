-- Prove2me | Theorems.hex_b5.hex_fc.Thm_PolyaBridge_CompactSpectral_spectralThreshold_antitone
-- name    : PolyaBridge.CompactSpectral.spectralThreshold_antitone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:59:19.79968+00:00
-- url     : https://prove2.me/theorems/b5fc2d8e-7a12-5288-b980-bb3c01adebd2
-- title:
--   Compact Spectral: spectral Threshold antitone
-- statement:
--   The Compact Spectral construction uses the spectral Threshold antitone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4731-L4742
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4731-L4742

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
open PolyaBridge PolyaBridge.CompactSpectral
open Set
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem PolyaBridge.CompactSpectral.spectralThreshold_antitone {T : H →L[ℝ] H} {j k : ℕ} (hjk : j ≤ k) :
    SpectralThreshold T k ⊆ SpectralThreshold T j := by sorry
