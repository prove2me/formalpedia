-- Prove2me | Theorems.hex_c6.hex_58.Thm_GlobalTheory_CompanionTheory_RgTransport_component_zero_matrix_action
-- name    : GlobalTheory.CompanionTheory.RgTransport.component_zero_matrix_action
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:30:40.919037+00:00
-- url     : https://prove2.me/theorems/c6586c45-4ee9-5572-b074-ce0de83d8675
-- title:
--   Rg Transport: component zero matrix action
-- statement:
--   The Rg Transport construction uses the component zero matrix action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetTransport.lean#L412-L417
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetTransport.lean#L412-L417

import Mathlib
import Definitions.hex_61.hex_c2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HasCharSub
import Definitions.hex_f3.hex_5f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantAntiHomomorphismStatement
import Definitions.hex_87.hex_8a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviSubspaceInvariantUnderBlocksStatement
import Definitions.hex_92.hex_9c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantBlockEigenvalueStatement
import Definitions.hex_b8.hex_1d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_TensorQuotientQuantumDeterminantEigenStatement
import Definitions.hex_1b.hex_4b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetTransport
import Theorems.hex_d2.hex_29.Thm_GlobalTheory_IterationConvergence_step
import Theorems.hex_3d.hex_a3.Thm_GlobalTheory_QuadSymbol_NormIndex_step
import Theorems.hex_6d.hex_e5.Thm_GlobalTheory_UnitaryTransvection_step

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
variable (X : GMod n) {A : Matrix (Fin n) (Fin n) ℂ} (B : GradBasis A) (z : ℂ)

theorem GlobalTheory.CompanionTheory.RgTransport.component_zero_matrix_action (i : Fin n) (Y : Matrix (Fin n) (Fin n) ℂ) (u : (step X z).V) :
    comp0 X z i (actM (step X z).E Y u) = actM X.E Y (comp0 X z i u) + ∑ b, Y i b • comp0 X z b u := by sorry
