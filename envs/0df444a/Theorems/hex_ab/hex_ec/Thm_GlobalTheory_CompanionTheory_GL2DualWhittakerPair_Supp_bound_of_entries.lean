-- Prove2me | Theorems.hex_ab.hex_ec.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Supp_bound_of_entries
-- name    : GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Supp.bound_of_entries
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:51:00.289083+00:00
-- url     : https://prove2.me/theorems/abece064-42e1-5641-971c-8bdb6b99456b
-- title:
--   Supp: bound of entries
-- statement:
--   The Supp construction uses the bound of entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightPartialFourierSupportBounded.lean#L158-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightPartialFourierSupportBounded.lean#L158-L163

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_c9.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PartialFourierInversion
import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightPartialFourierSupportBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Supp

theorem GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Supp.bound_of_entries {a b c d S R₀ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hS : a + b ≤ S) (hR : 0 ≤ R₀)
    (hc : c ≤ R₀) (hd : d ≤ R₀) : a * c + b * d ≤ S * R₀ := by sorry
