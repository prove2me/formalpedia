-- Prove2me | Theorems.hex_5c.hex_87.Thm_GlobalTheory_PolarU_Conj_adMat_conj
-- name    : GlobalTheory.PolarU.Conj.adMat_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:16:34.803455+00:00
-- url     : https://prove2.me/theorems/5c87fa30-bc7c-5365-bb90-f1ccee80b78e
-- title:
--   Conj: ad Mat conj
-- statement:
--   The Conj construction uses the ad Mat conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PolarJacobianBlockDiagConjInvariant.lean#L83-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PolarJacobianBlockDiagConjInvariant.lean#L83-L89

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_15.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolarJacobianBlockDiagConjInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PolarU GlobalTheory.PolarU.Conj
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
open scoped Kronecker
variable {p q : ℕ}

theorem GlobalTheory.PolarU.Conj.adMat_conj {k k' : Mat p q} (h : k * k' = 1) (Y : Mat p q) :
    adMat (k * Y * k') = (k ⊗ₖ k'ᵀ) * adMat Y * (k' ⊗ₖ kᵀ) := by sorry
