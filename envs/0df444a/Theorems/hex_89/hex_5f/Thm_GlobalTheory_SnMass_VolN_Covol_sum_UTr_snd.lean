-- Prove2me | Theorems.hex_89.hex_5f.Thm_GlobalTheory_SnMass_VolN_Covol_sum_UTr_snd
-- name    : GlobalTheory.SnMass.VolN.Covol.sum_UTr_snd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:02:01.859736+00:00
-- url     : https://prove2.me/theorems/895f83e1-6245-5b56-9a39-7fb5b5e0626d
-- title:
--   Covol: sum UTr snd
-- statement:
--   The Covol construction uses the sum UTr snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentRadicalBlockCovolumesProd.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentRadicalBlockCovolumesProd.lean#L21-L31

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

theorem GlobalTheory.SnMass.VolN.Covol.sum_UTr_snd (r : ℕ) (v : Fin r → ℝ) :
    ∑ p : UTr r, v p.1.2 = ∑ b : Fin r, ((b : ℕ) : ℝ) * v b := by sorry
