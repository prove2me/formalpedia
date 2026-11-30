-- Prove2me | Theorems.hex_c3.hex_e9.Thm_GlobalTheory_Amp_YInv_besselUnipotent_mulVec_middle_vec
-- name    : GlobalTheory.Amp.YInv.besselUnipotent_mulVec_middle_vec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:22:08.113619+00:00
-- url     : https://prove2.me/theorems/c3e9c4d2-ba7a-5744-a30f-437438ec5d9e
-- title:
--   YInv: bessel Unipotent mul Vec middle vec
-- statement:
--   The YInv construction uses the bessel Unipotent mul Vec middle vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselUnipotentMulVecMiddleVec.lean#L151-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselUnipotentMulVecMiddleVec.lean#L151-L175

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

theorem GlobalTheory.Amp.YInv.besselUnipotent_mulVec_middle_vec {n : Mat k r} (hn : n ∈ Nset k r) {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) :
    ∃ c : Fin r → ℂ, n *ᵥ z = z + ∑ b : Fin r, c b • bvec (eI k r b) := by sorry
