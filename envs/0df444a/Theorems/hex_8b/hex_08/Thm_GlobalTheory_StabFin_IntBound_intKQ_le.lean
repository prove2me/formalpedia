-- Prove2me | Theorems.hex_8b.hex_08.Thm_GlobalTheory_StabFin_IntBound_intKQ_le
-- name    : GlobalTheory.StabFin.IntBound.intKQ_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:11:08.524329+00:00
-- url     : https://prove2.me/theorems/8b0822f8-e00d-56d6-a61a-020577bc971b
-- title:
--   Int Bound: int KQ le
-- statement:
--   The Int Bound construction uses the int KQ le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorMapEigenvalueNormBound.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorMapEigenvalueNormBound.lean#L25-L33

import Mathlib
import Definitions.hex_d3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMemConj
import Definitions.hex_46.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairRegularImageAtP
import Definitions.hex_6f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorMapEigenvalueNormBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.StabFin
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.StabFin GlobalTheory.StabFin.IntBound
variable (p : ℕ) [Fact p.Prime] (Kw : IntermediateField ℚ_[p] (PadicAlgCl p)) (r : ℕ)

theorem GlobalTheory.StabFin.IntBound.intKQ_le : intKQ p Kw r ≤ (ReciprocityTheory.DiscreteGroups.LocalClassField.Obar p).toSubring.comap (mu p Kw r) := by sorry
