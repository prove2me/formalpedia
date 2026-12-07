-- Prove2me | Theorems.hex_77.hex_ce.Thm_P2M_GlobalTheory_CompanionTheory_SW_PiLocalization__VecFree_sum_vec_succ_4ae61caf14ba
-- name    : P2M_GlobalTheory_CompanionTheory_SW_PiLocalization__VecFree_sum_vec_succ_4ae61caf14ba
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:36:10.990794+00:00
-- url     : https://prove2.me/theorems/77ce9144-2bb4-52d7-89a0-1e7d856d9e93
-- title:
--   P2 M Global Theory Companion Theory SW Pi Localization  Vec Free sum vec succ 4ae61caf14ba: P2 M Global Theory Companion Theory SW Pi Localization  Vec Free sum vec succ 4ae61caf14ba
-- statement:
--   The P2 M Global Theory Companion Theory SW Pi Localization  Vec Free sum vec succ 4ae61caf14ba construction uses the P2 M Global Theory Companion Theory SW Pi Localization  Vec Free sum vec succ 4ae61caf14ba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LinearIndependentExtendByUnitVector.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LinearIndependentExtendByUnitVector.lean#L18-L23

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

theorem P2M_GlobalTheory_CompanionTheory_SW_PiLocalization__VecFree_sum_vec_succ_4ae61caf14ba (α : K) (c : Fin n → K) (X : Fin n → Fin M → K) (g : Fin (n + 1) → K)
    (i : Fin M) :
    (∑ a, g a • (vec α c X : Fin (n + 1) → Fin (M + 1) → K) a) i.succ
      = (∑ j : Fin n, g j.succ • X j) i := by sorry

alias «GlobalTheory».«CompanionTheory».«SW».«PiLocalization₂».«VecFree».«sum_vec_succ» := P2M_GlobalTheory_CompanionTheory_SW_PiLocalization__VecFree_sum_vec_succ_4ae61caf14ba
