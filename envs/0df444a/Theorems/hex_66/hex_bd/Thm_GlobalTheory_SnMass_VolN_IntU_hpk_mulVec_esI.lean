-- Prove2me | Theorems.hex_66.hex_bd.Thm_GlobalTheory_SnMass_VolN_IntU_hpk_mulVec_esI
-- name    : GlobalTheory.SnMass.VolN.IntU.hpk_mulVec_esI
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:01:16.290788+00:00
-- url     : https://prove2.me/theorems/66bdf49d-0956-5d5e-b7be-28fcc7facab7
-- title:
--   Int U: hpk mul Vec es I
-- statement:
--   The Int U construction uses the hpk mul Vec es I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegralUnipotentEntryMemInverseDifferentLattice.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegralUnipotentEntryMemInverseDifferentLattice.lean#L16-L18

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_21.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualTupleIdealsCastAdd
import Definitions.hex_95.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentEntryMemInverseDifferentLattice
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
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.IntU

theorem GlobalTheory.SnMass.VolN.IntU.hpk_mulVec_esI (k r : ℕ) (a : Fin r) (z : Fin (2 * r + k + 1) → ℂ) :
    (Hpk k r *ᵥ z) (esI k r a) = z (eI k r a) := by sorry
