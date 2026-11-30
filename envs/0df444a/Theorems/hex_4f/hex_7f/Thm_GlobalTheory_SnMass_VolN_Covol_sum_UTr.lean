-- Prove2me | Theorems.hex_4f.hex_7f.Thm_GlobalTheory_SnMass_VolN_Covol_sum_UTr
-- name    : GlobalTheory.SnMass.VolN.Covol.sum_UTr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:02:01.684345+00:00
-- url     : https://prove2.me/theorems/4f7f4445-5344-5dc6-a2db-83556e2e3191
-- title:
--   Covol: sum UTr
-- statement:
--   The Covol construction uses the sum UTr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentRadicalBlockCovolumesProd.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentRadicalBlockCovolumesProd.lean#L33-L36

import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_5f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalBlockCovolumesProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.Covol

theorem GlobalTheory.SnMass.VolN.Covol.sum_UTr (r : ℕ) (u v : Fin r → ℝ) :
    ∑ p : UTr r, (u p.1.1 + v p.1.2) =
      ∑ a : Fin r, (((r - 1 - (a : ℕ) : ℕ) : ℝ) * u a + ((a : ℕ) : ℝ) * v a) := by sorry
