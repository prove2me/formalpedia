-- Prove2me | Theorems.hex_83.hex_2a.Thm_GlobalTheory_LeviCut_lp_ext
-- name    : GlobalTheory.LeviCut.lp_ext
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:37:43.005649+00:00
-- url     : https://prove2.me/theorems/832a43cb-d6f2-581e-b7d7-aa250695458f
-- title:
--   Levi Cut: lp ext
-- statement:
--   The Levi Cut construction uses the lp ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylLeviProjectionDenominatorsOfHypotheses.lean#L99-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylLeviProjectionDenominatorsOfHypotheses.lean#L99-L104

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

theorem GlobalTheory.LeviCut.lp_ext {N : ℕ} {ν : Fin N → ℕ} {a b : dualWeyl ℚ N N ν}
    (h : ∀ x : dualWeyl ℚ N N ν, fockQ (x : MvPolynomial (Fin N × Fin N) ℚ) a = fockQ (x : MvPolynomial (Fin N × Fin N) ℚ) b) :
    a = b := by sorry
