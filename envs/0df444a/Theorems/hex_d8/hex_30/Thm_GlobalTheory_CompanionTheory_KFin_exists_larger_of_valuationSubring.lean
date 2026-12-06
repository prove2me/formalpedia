-- Prove2me | Theorems.hex_d8.hex_30.Thm_GlobalTheory_CompanionTheory_KFin_exists_larger_of_valuationSubring
-- name    : GlobalTheory.CompanionTheory.KFin.exists_larger_of_valuationSubring
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T20:16:43.608186+00:00
-- url     : https://prove2.me/theorems/d830a42e-7b36-567f-b952-e63bbc2e3e19
-- title:
--   KFin: exists larger of valuation Subring
-- statement:
--   The KFin construction uses the exists larger of valuation Subring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitOrderFgIdealProduct.lean#L11-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitOrderFgIdealProduct.lean#L11-L20

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Definitions.hex_d7.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitOrderFgIdealProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin

theorem GlobalTheory.CompanionTheory.KFin.exists_larger_of_valuationSubring {k : Type} [Field k] (O : ValuationSubring k) (a b : k) :
    ∃ c : k, (c = a ∨ c = b) ∧ (∃ u ∈ O, a = c * u) ∧ (∃ u ∈ O, b = c * u) := by sorry
