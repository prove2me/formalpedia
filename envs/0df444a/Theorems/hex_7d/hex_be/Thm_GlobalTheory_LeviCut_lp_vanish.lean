-- Prove2me | Theorems.hex_7d.hex_be.Thm_GlobalTheory_LeviCut_lp_vanish
-- name    : GlobalTheory.LeviCut.lp_vanish
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:29:57.550969+00:00
-- url     : https://prove2.me/theorems/7dbec604-3812-5192-b806-8cc3796704a7
-- title:
--   Levi Cut: lp vanish
-- statement:
--   The Levi Cut construction uses the lp vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylLeviProjectionDenominatorsOfHypotheses.lean#L125-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylLeviProjectionDenominatorsOfHypotheses.lean#L125-L150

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

theorem GlobalTheory.LeviCut.lp_vanish (hDer : ResDer) (p q : ℕ) (ν : Fin (p + q) → ℕ) (μ : ℕ → ℤ) (x : dualWeyl ℚ (p + q) (p + q) ν)
    (hx : IsWt (p + q) (eV (p + q) ν) μ x)
    (hlt : ∑ c ∈ Finset.range p, μ c < ∑ c ∈ Finset.range p, wtZ ν c) : lpT p q ν x = 0 := by sorry
