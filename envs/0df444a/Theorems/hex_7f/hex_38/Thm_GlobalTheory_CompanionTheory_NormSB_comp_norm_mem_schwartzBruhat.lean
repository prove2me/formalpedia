-- Prove2me | Theorems.hex_7f.hex_38.Thm_GlobalTheory_CompanionTheory_NormSB_comp_norm_mem_schwartzBruhat
-- name    : GlobalTheory.CompanionTheory.NormSB.comp_norm_mem_schwartzBruhat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:28:46.204477+00:00
-- url     : https://prove2.me/theorems/7f3849b6-c33a-51b6-9e4e-8015749e8e8d
-- title:
--   Norm SB: comp norm mem schwartz Bruhat
-- statement:
--   The Norm SB construction uses the comp norm mem schwartz Bruhat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzNormFormPullback.lean#L59-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzNormFormPullback.lean#L59-L66

import Mathlib
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_b8.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzNormFormPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal
noncomputable section

theorem GlobalTheory.CompanionTheory.NormSB.comp_norm_mem_schwartzBruhat :
    ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [MeasurableSpace E] [BorelSpace E] [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E] [Fact (Module.finrank F E = 2)] (f : F → ℂ), f ∈ schwartzBruhat F → (fun x : E => f (Algebra.norm F x)) ∈ schwartzBruhat E := by sorry
