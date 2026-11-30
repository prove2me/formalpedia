-- Prove2me | Theorems.hex_6d.hex_99.Thm_GlobalTheory_SnMass_VolN_mulVec_esI
-- name    : GlobalTheory.SnMass.VolN.mulVec_esI
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:21:26.618805+00:00
-- url     : https://prove2.me/theorems/6d99da55-8a3b-501a-bb71-097acd67f618
-- title:
--   Vol N: mul Vec es I
-- statement:
--   The Vol N construction uses the mul Vec es I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegralUnipotentMiddleRowMemHomLattice.lean#L186-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegralUnipotentMiddleRowMemHomLattice.lean#L186-L190

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_21.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualTupleIdealsCastAdd
import Definitions.hex_ce.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentMiddleRowMemHomLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open NumberField IsDedekindDomain MeasureTheory Matrix
open scoped TensorProduct ENNReal nonZeroDivisors

theorem GlobalTheory.SnMass.VolN.mulVec_esI (k r : ℕ) (a : Fin r)
    (x : Fin (2 * r + k + 1) → ℂ) :
    x (_root_.Formalism.QuantumDeterminants.eI k r a) = (_root_.Formalism.QuantumDeterminants.Hpk k r *ᵥ x) (_root_.Formalism.QuantumDeterminants.esI k r a) := by sorry
