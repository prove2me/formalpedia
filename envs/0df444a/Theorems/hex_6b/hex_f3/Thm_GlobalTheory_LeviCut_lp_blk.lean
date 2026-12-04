-- Prove2me | Theorems.hex_6b.hex_f3.Thm_GlobalTheory_LeviCut_lp_blk
-- name    : GlobalTheory.LeviCut.lp_blk
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:37:54.267523+00:00
-- url     : https://prove2.me/theorems/6bf3ecee-7f77-543f-a9c4-9c3e8e7ce483
-- title:
--   Levi Cut: lp blk
-- statement:
--   The Levi Cut construction uses the lp blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylLeviProjectionDenominatorsOfHypotheses.lean#L186-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylLeviProjectionDenominatorsOfHypotheses.lean#L186-L195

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

theorem GlobalTheory.LeviCut.lp_blk (r : ℕ) (μ : Fin r → ℕ) (hμ : Antitone μ) (c : ℕ)
    (hc : ∀ x ∈ dualWeyl ℤ r r μ, (c : ℤ) • x ∈ weyl ℤ r r le_rfl μ) (f g : MvPolynomial (Fin r × Fin r) ℤ)
    (hf : f ∈ dualWeyl ℤ r r μ) (hg : g ∈ dualWeyl ℤ r r μ) :
    ∃ z : ℤ, (c : ℚ) * fockQ (intQ r r f) (intQ r r g) = z * fockQ (hw ℚ le_rfl μ) (hw ℚ le_rfl μ) := by sorry
