-- Prove2me | Theorems.hex_a3.hex_8a.Thm_GlobalTheory_FibreInt_flatOf_single_I
-- name    : GlobalTheory.FibreInt.flatOf_single_I
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:18:34.330945+00:00
-- url     : https://prove2.me/theorems/a38a1cc3-9b98-5726-b78b-fb96f8b479fe
-- title:
--   Fibre Int: flat Of single I
-- statement:
--   The Fibre Int construction uses the flat Of single I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormFibreIntegralEqOne.lean#L22-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormFibreIntegralEqOne.lean#L22-L30

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapFlatDerivativeStatement
import Definitions.hex_34.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgePowerEqFactorialDetStatement
import Definitions.hex_cb.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumePeriodTorusEqDetImaginaryStatement
import Definitions.hex_18.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormFibreIntegralEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FibreInt

theorem GlobalTheory.FibreInt.flatOf_single_I {g : ℕ} (τ0 : Matrix (Fin g) (Fin g) ℂ) (i : Fin g) :
    flatOf τ0 (Pi.single i Complex.I) = Sum.elim ((τ0.map Complex.im)⁻¹ i)
      (-((τ0.map Complex.im)⁻¹ i ᵥ* τ0.map Complex.re)) := by sorry
