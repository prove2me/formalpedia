-- Prove2me | Theorems.hex_d4.hex_8b.Thm_GlobalTheory_T_finrank_ker_le_hilbertSchmidtNormSq_sub_id
-- name    : GlobalTheory.T.finrank_ker_le_hilbertSchmidtNormSq_sub_id
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:38:37.410274+00:00
-- url     : https://prove2.me/theorems/d48b24fe-f9c8-4bb4-9ffd-a6fbafb0eb62
-- title:
--   T: finrank ker le hilbert Schmidt Norm Sq sub id
-- statement:
--   The T construction uses the finrank ker le hilbert Schmidt Norm Sq sub id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FinrankKerLeHilbertSchmidtNormSqSubIdStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FinrankKerLeHilbertSchmidtNormSqSubIdStatement.lean#L7-L8

import Mathlib
import Definitions.hex_7d.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinrankKerLeHilbertSchmidtNormSqSubId
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_9b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinrankKerLeHilbertSchmidtNormSqSubIdStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finrank_ker_le_hilbertSchmidtNormSq_sub_id : ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (K : V →L[ℂ] V) (N : Submodule ℂ V), (∀ x ∈ N, K x = 0) → (Module.finrank ℂ N : ℝ) ≤ hsNormSq (K - ContinuousLinearMap.id ℂ V) := by sorry
