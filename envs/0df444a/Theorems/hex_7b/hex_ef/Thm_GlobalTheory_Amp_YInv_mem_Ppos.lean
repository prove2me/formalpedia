-- Prove2me | Theorems.hex_7b.hex_ef.Thm_GlobalTheory_Amp_YInv_mem_Ppos
-- name    : GlobalTheory.Amp.YInv.mem_Ppos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T05:39:55.654082+00:00
-- url     : https://prove2.me/theorems/7befd477-90f3-43b4-9812-19f6895a6beb
-- title:
--   YInv: mem Ppos
-- statement:
--   The YInv construction uses the mem Ppos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselUnipotentMulVecMiddleVec.lean#L252-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselUnipotentMulVecMiddleVec.lean#L252-L255

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_ee.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselUnipotentMulVecMiddleVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.YInv
variable {k r : ℕ}

theorem GlobalTheory.Amp.YInv.mem_Ppos (z z' : Fin (2 * r + k + 1) → ℂ) (γ x : Mat k r) (p : EuclideanSpace ℂ (Fin (2 * r + k + 1))) :
    p ∈ Ppos k r z z' γ x ↔ (Hpk k r - 1) *ᵥ WithLp.ofLp p = 0 ∧
      x *ᵥ WithLp.ofLp p ∈ Hcom k r z z' γ ⊔ Xsp k r := by sorry
