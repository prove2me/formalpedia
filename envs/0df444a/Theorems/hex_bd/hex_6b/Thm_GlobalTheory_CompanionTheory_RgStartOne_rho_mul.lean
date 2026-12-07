-- Prove2me | Theorems.hex_bd.hex_6b.Thm_GlobalTheory_CompanionTheory_RgStartOne_rho_mul
-- name    : GlobalTheory.CompanionTheory.RgStartOne.rho_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:14:04.434864+00:00
-- url     : https://prove2.me/theorems/bd6b1b9f-063a-5465-b205-156a65b345e4
-- title:
--   Rg Start One: rho mul
-- statement:
--   The Rg Start One construction uses the rho mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetInitial.lean#L65-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetInitial.lean#L65-L69

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_13.hex_09.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_PolynomialNilpotentPath
import Definitions.hex_61.hex_c2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HasCharSub
import Definitions.hex_ab.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsEvalAtOfMem
import Definitions.hex_44.hex_7b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetInitial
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgStartOne
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J Formalism.REAL ReciprocityTheory.ChartRestriction.DS GlobalTheory.SmGL GlobalTheory.CompanionTheory.RgTransport
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.RgStartOne.rho_mul (S W' : Submodule ℂ (Module.Dual ℂ V)) (T T' : ↥(stabD S ⊓ stabD W')) :
    rho S W' (T * T') = rho S W' T' * rho S W' T := by sorry
