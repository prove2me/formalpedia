-- Prove2me | Theorems.hex_ca.hex_6e.Thm_P2M_GlobalTheory_CompanionTheory_SW_PiLocalization__VecFree_linearIndependent_vec_iff_3b91493d52d1
-- name    : P2M_GlobalTheory_CompanionTheory_SW_PiLocalization__VecFree_linearIndependent_vec_iff_3b91493d52d1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:36:28.029762+00:00
-- url     : https://prove2.me/theorems/ca6e5500-9f41-556f-9d40-491e7200ca70
-- title:
--   P2 M Global Theory Companion Theory SW Pi Localization  Vec Free linear Independent vec iff 3b91493d52d1: P2 M Global Theory Companion Theory SW Pi Localization  Vec Free linear Independent vec iff 3b
-- statement:
--   The P2 M Global Theory Companion Theory SW Pi Localization  Vec Free linear Independent vec iff 3b91493d52d1 construction uses the P2 M Global Theory Companion Theory SW Pi Localization  Vec Free linear Independent vec iff 3b91493d52d1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LinearIndependentExtendByUnitVector.lean#L25-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LinearIndependentExtendByUnitVector.lean#L25-L56

import Mathlib
import Definitions.hex_df.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianMeasureData
import Definitions.hex_d4.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearlyIndependentFramesOpenStatement
import Definitions.hex_48.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearIndependentExtendByUnitVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.PiLocalization₂ GlobalTheory.CompanionTheory.SW.StageF GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.PiLocalization₂ GlobalTheory.CompanionTheory.SW.PiLocalization₂.VecFree
variable {K : Type} [CommRing K] {M n : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_SW_PiLocalization__VecFree_linearIndependent_vec_iff_3b91493d52d1 (K : Type) [CommRing K] (M n : ℕ) (α : K) (hα : IsUnit α)
    (c : Fin n → K) (X : Fin n → Fin M → K) :
    LinearIndependent K (vec α c X : Fin (n + 1) → Fin (M + 1) → K) ↔ LinearIndependent K X := by sorry

alias «GlobalTheory».«CompanionTheory».«SW».«PiLocalization₂».«VecFree».«linearIndependent_vec_iff» := P2M_GlobalTheory_CompanionTheory_SW_PiLocalization__VecFree_linearIndependent_vec_iff_3b91493d52d1
