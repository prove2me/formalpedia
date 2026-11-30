-- Prove2me | Theorems.hex_bb.hex_1d.Thm_GlobalTheory_Amp_YInv_N_sup
-- name    : GlobalTheory.Amp.YInv.N_sup
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:22:09.062534+00:00
-- url     : https://prove2.me/theorems/bb1d55b5-60a5-5c13-b951-4098b80c45c1
-- title:
--   YInv: N sup
-- statement:
--   The YInv construction uses the N sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselUnipotentMulVecMiddleVec.lean#L245-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselUnipotentMulVecMiddleVec.lean#L245-L250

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

theorem GlobalTheory.Amp.YInv.N_sup {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hz' : inWb k r z') {γ n₁ n₂ : Mat k r}
    (h₁ : n₁ ∈ Nset k r) (h₂ : n₂ ∈ Nset k r) {w : Fin (2 * r + k + 1) → ℂ}
    (hw : w ∈ Hcom k r z z' (n₁ * γ * n₂) ⊔ Xsp k r) : n₂ *ᵥ w ∈ Hcom k r z z' γ ⊔ Xsp k r := by sorry
