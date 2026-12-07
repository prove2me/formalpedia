-- Prove2me | Theorems.hex_6f.hex_ae.Thm_P2M_GlobalTheory_CompanionTheory_SW_PiLocalization__VecFree_sum_vec_zero_608ee2dbda32
-- name    : P2M_GlobalTheory_CompanionTheory_SW_PiLocalization__VecFree_sum_vec_zero_608ee2dbda32
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:36:10.553791+00:00
-- url     : https://prove2.me/theorems/6fae16f4-d63d-54de-96d1-30857ea048b5
-- title:
--   P2 M Global Theory Companion Theory SW Pi Localization  Vec Free sum vec zero 608ee2dbda32: P2 M Global Theory Companion Theory SW Pi Localization  Vec Free sum vec zero 608ee2dbda32
-- statement:
--   The P2 M Global Theory Companion Theory SW Pi Localization  Vec Free sum vec zero 608ee2dbda32 construction uses the P2 M Global Theory Companion Theory SW Pi Localization  Vec Free sum vec zero 608ee2dbda32 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LinearIndependentExtendByUnitVector.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LinearIndependentExtendByUnitVector.lean#L12-L16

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

theorem P2M_GlobalTheory_CompanionTheory_SW_PiLocalization__VecFree_sum_vec_zero_608ee2dbda32 (α : K) (c : Fin n → K) (X : Fin n → Fin M → K) (g : Fin (n + 1) → K) :
    (∑ a, g a • (vec α c X : Fin (n + 1) → Fin (M + 1) → K) a) 0
      = g 0 * α + ∑ j : Fin n, g j.succ * c j := by sorry

alias «GlobalTheory».«CompanionTheory».«SW».«PiLocalization₂».«VecFree».«sum_vec_zero» := P2M_GlobalTheory_CompanionTheory_SW_PiLocalization__VecFree_sum_vec_zero_608ee2dbda32
