-- Prove2me | Theorems.hex_94.hex_32.Thm_GlobalTheory_LKDef_Regroup_mkPair_rel_conj
-- name    : GlobalTheory.LKDef.Regroup.mkPair_rel_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:41:04.296878+00:00
-- url     : https://prove2.me/theorems/9432d029-1d70-5a76-b2a0-1abdad33bd5f
-- title:
--   Regroup: mk Pair rel conj
-- statement:
--   The Regroup construction uses the mk Pair rel conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DformRelEquivalence.lean#L50-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DformRelEquivalence.lean#L50-L58

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_10.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_03.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrbitFibreSwap
import Definitions.hex_76.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DformRelEquivalence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LKDef GlobalTheory.LKDef.Regroup
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p}

theorem GlobalTheory.LKDef.Regroup.mkPair_rel_conj (B : DForm G) (w z w' : GlobalTheory.LKCx.grp G B.β) (hw : z * w * z⁻¹ = w') (h h') :
    (mkPair B w h).Rel (mkPair B w' h') := by sorry
