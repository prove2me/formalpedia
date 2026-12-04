-- Prove2me | Theorems.hex_cb.hex_5f.Thm_GlobalTheory_CompanionTheory_CMMirror_isHt_neg
-- name    : GlobalTheory.CompanionTheory.CMMirror.isHt_neg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:25:56.886855+00:00
-- url     : https://prove2.me/theorems/cb5f5118-fc29-5e1f-8210-5ceffee020e5
-- title:
--   CMMirror: is Ht neg
-- statement:
--   The CMMirror construction uses the is Ht neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantMultiplierMirabolic.lean#L212-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantMultiplierMirabolic.lean#L212-L219

import Mathlib
import Definitions.hex_a5.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_DictInf
import Definitions.hex_bc.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantMultiplierMirabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CMMirror
open Matrix PositivityTheory.RgEis
open scoped NumberField.AdeleRing
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl

theorem GlobalTheory.CompanionTheory.CMMirror.isHt_neg {G : Type} [Group G] [TopologicalSpace G] {Γ K : Subgroup G} {b : G → ℝ}
    (h : IsHt Γ K ⊤ b) : IsHt Γ K ⊤ fun g => - b g := by sorry
