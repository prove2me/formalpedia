-- Prove2me | Theorems.hex_7d.hex_56.Thm_GlobalTheory_CompanionTheory_RgStartOne_re_lt
-- name    : GlobalTheory.CompanionTheory.RgStartOne.re_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:14:18.696648+00:00
-- url     : https://prove2.me/theorems/7d561219-9530-5ff8-af1f-a9cdc170fbad
-- title:
--   Rg Start One: re lt
-- statement:
--   The Rg Start One construction uses the re lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetInitial.lean#L400-L446
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetInitial.lean#L400-L446

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_13.hex_09.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_PolynomialNilpotentPath
import Definitions.hex_61.hex_c2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HasCharSub
import Definitions.hex_ab.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsEvalAtOfMem
import Definitions.hex_44.hex_7b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetInitial
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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
open Polynomial

theorem GlobalTheory.CompanionTheory.RgStartOne.re_lt {n : ℕ} {M : GMod n} {A : Matrix (Fin n) (Fin n) ℂ} (F : Filt M A)
    (W' : Submodule ℂ (Module.Dual ℂ M.V)) (φ : Module.Dual ℂ M.V) (z : ℂ) (s0 : ℝ)
    (hLF : LocFinA F) (hs0 : F.N s0 = ⊤) (hst : ∀ a b, ∀ ψ ∈ W', contraE M a b ψ ∈ W')
    (hφ : φ ∈ W F) (hn : φ ∉ W') (hz : φ ∘ₗ actM M.E A - z • φ ∈ W') : z.re < s0 := by sorry
