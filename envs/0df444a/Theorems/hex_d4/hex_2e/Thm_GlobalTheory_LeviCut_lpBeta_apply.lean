-- Prove2me | Theorems.hex_d4.hex_2e.Thm_GlobalTheory_LeviCut_lpBeta_apply
-- name    : GlobalTheory.LeviCut.lpBeta_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T18:23:39.937892+00:00
-- url     : https://prove2.me/theorems/d42ec5fb-f854-58d3-9327-78572d173820
-- title:
--   Levi Cut: lp Beta apply
-- statement:
--   The Levi Cut construction uses the lp Beta apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylLeviProjectionDenominatorsOfHypotheses.lean#L85-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylLeviProjectionDenominatorsOfHypotheses.lean#L85-L86

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_2c.hex_89.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ClosedEqNabla
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
import Definitions.hex_c9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLeviProjectionDenominatorsOfHypotheses
import Theorems.hex_9f.hex_35.Thm_Formalism_GradedWeylDivisibility_lclosedeq_fd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LeviCut
attribute [local instance] Formalism.GradedWeylDivisibility.lclosedeq_fd

theorem GlobalTheory.LeviCut.lpBeta_apply (p q : ℕ) (ν : Fin (p + q) → ℕ) (x y : dualWeyl ℚ (p + q) (p + q) ν) :
    lpBeta p q ν x y = lpK p q ν * lpTen p q (resT ℚ p q x) (resT ℚ p q y) := by sorry
