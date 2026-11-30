-- Prove2me | Theorems.hex_5f.hex_92.Thm_GlobalTheory_HolDS_haar_unimodular
-- name    : GlobalTheory.HolDS.haar_unimodular
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:31:52.091054+00:00
-- url     : https://prove2.me/theorems/5f927e95-ea25-53dd-bae6-30c7fc937baf
-- title:
--   Hol DS: haar unimodular
-- statement:
--   The Hol DS construction uses the haar unimodular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EqOneOfSmulHaarEq.lean#L23-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EqOneOfSmulHaarEq.lean#L23-L58

import Mathlib
import Definitions.hex_e4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InstSecondCountable
import Definitions.hex_62.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BlockOrdFinSumFinEquiv
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_a3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqOneOfSmulHaarEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.HolDS Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.HolDS

theorem GlobalTheory.HolDS.haar_unimodular : ∀ (p q : ℕ) (T : GrpData p q), T.haar.IsMulRightInvariant ∧ T.haar.IsInvInvariant := by sorry
