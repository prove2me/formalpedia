-- Prove2me | Theorems.hex_6d.hex_c2.Thm_GlobalTheory_CompanionTheory_GaussLam_Til_gTil_mem
-- name    : GlobalTheory.CompanionTheory.GaussLam.Til.gTil_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:28:04.667906+00:00
-- url     : https://prove2.me/theorems/6dc2a2a4-6284-5b0a-9e9a-036f613fe59f
-- title:
--   Til: g Til mem
-- statement:
--   The Til construction uses the g Til mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuadraticCharacterNormGroup.lean#L64-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuadraticCharacterNormGroup.lean#L64-L101

import Mathlib
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_67.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticCharacterNormGroup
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaussLam GlobalTheory.CompanionTheory.GaussLam.Til
open Topology
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable (E : Type) [CommRing E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.GaussLam.Til.gTil_mem {η : Fˣ →* ℂˣ} (hc : Continuous η)
    (hη : ∀ a : Fˣ, ((η a : ℂˣ) : ℂ) = nsg E (a : F)) {g : F → ℂ} (hg : g ∈ schwartzBruhat F)
    (h0 : g 0 = 0) : gTil E g ∈ schwartzBruhat F := by sorry
