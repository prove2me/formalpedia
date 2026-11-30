-- Prove2me | Theorems.hex_58.hex_dd.Thm_GlobalTheory_IndField_leviProj_map
-- name    : GlobalTheory.IndField.leviProj_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:00:41.345939+00:00
-- url     : https://prove2.me/theorems/58dddde9-73cf-4e7c-af11-907eaebef932
-- title:
--   Ind Field: levi Proj map
-- statement:
--   The Ind Field construction uses the levi Proj map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ParabolicInductionCompGeneralLinearGroupMapOfFie.lean#L91-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ParabolicInductionCompGeneralLinearGroupMapOfFie.lean#L91-L94

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_47.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicInductionCompGeneralLinearGroupMapOfFie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil Matrix
open GlobalTheory GlobalTheory.IndField
variable {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α]
  [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)] [Fintype n] [DecidableEq n]
variable {R S : Type} [CommRing R] [CommRing S]

theorem GlobalTheory.IndField.leviProj_map (e : (Σ a, m a) ≃ n) (φ : R →+* S) (p : parab R e) :
    leviProj S e ⟨GeneralLinearGroup.map φ (p : GL n R), map_mem_parab e φ p⟩ =
      blockMap φ (leviProj R e p) := by sorry
