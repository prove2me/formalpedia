-- Prove2me | Theorems.hex_a3.hex_77.Thm_GlobalTheory_SepReal_VolBallPf_hsn_mul
-- name    : GlobalTheory.SepReal.VolBallPf.hsn_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:50:21.404229+00:00
-- url     : https://prove2.me/theorems/a3772a02-f617-59d1-9c57-ba5567168a04
-- title:
--   Vol Ball Pf: hsn mul
-- statement:
--   The Vol Ball Pf construction uses the hsn mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/VolumeOfBallBound.lean#L55-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/VolumeOfBallBound.lean#L55-L55

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_09.hex_7e.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FrobeniusBoundOfMulNearOne
import Definitions.hex_a5.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CardLeOfSeparated
import Definitions.hex_d1.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VolumeOfBallBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SepReal GlobalTheory.SepReal.VolBallPf

theorem GlobalTheory.SepReal.VolBallPf.hsn_mul {m : ℕ} (A B : Mat m) : hsn (A * B) ≤ hsn A * hsn B := by sorry
