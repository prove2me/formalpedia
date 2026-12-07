-- Prove2me | Theorems.hex_89.hex_16.Thm_GlobalTheory_CompanionTheory_RgTransport_sqMk_zero
-- name    : GlobalTheory.CompanionTheory.RgTransport.sqMk_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:30:44.378461+00:00
-- url     : https://prove2.me/theorems/8916bcc7-1b8c-5dce-9cd4-3e0a644b38de
-- title:
--   Rg Transport: sq Mk zero
-- statement:
--   The Rg Transport construction uses the sq Mk zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetTransport.lean#L290-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetTransport.lean#L290-L291

import Mathlib
import Definitions.hex_61.hex_c2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HasCharSub
import Definitions.hex_f3.hex_5f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantAntiHomomorphismStatement
import Definitions.hex_87.hex_8a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviSubspaceInvariantUnderBlocksStatement
import Definitions.hex_92.hex_9c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantBlockEigenvalueStatement
import Definitions.hex_b8.hex_1d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_TensorQuotientQuantumDeterminantEigenStatement
import Definitions.hex_1b.hex_4b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgTransport
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J Formalism.REAL ReciprocityTheory.ChartRestriction.DS GlobalTheory.SmGL
variable {n : ℕ}
variable (Y : GMod n) (S1 S2 : Submodule ℂ (Module.Dual ℂ Y.V)) (h1 : ∀ a b, ∀ φ ∈ S1, (Y.E a b).dualMap φ ∈ S1)
  (h2 : ∀ a b, ∀ φ ∈ S2, (Y.E a b).dualMap φ ∈ S2)

theorem GlobalTheory.CompanionTheory.RgTransport.sqMk_zero (x : S1) : sqMk Y S1 S2 h1 h2 x = 0 ↔ (x : Module.Dual ℂ Y.V) ∈ S2 := by sorry
