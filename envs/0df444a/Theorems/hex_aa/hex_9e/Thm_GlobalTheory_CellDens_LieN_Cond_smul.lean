-- Prove2me | Theorems.hex_aa.hex_9e.Thm_GlobalTheory_CellDens_LieN_Cond_smul
-- name    : GlobalTheory.CellDens.LieN.Cond.smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:40:57.333249+00:00
-- url     : https://prove2.me/theorems/aa9eda7b-8f8c-5f7c-8e77-0f6309202ad9
-- title:
--   Cond: smul
-- statement:
--   The Cond construction uses the smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LieEntriesUnipotentBesselNCharacterization.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LieEntriesUnipotentBesselNCharacterization.lean#L16-L19

import Mathlib
import Definitions.hex_13.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Dchart
import Definitions.hex_a1.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalBlockUnitriangularFlag
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_64.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieEntriesUnipotentBesselNCharacterization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.CellDens
open scoped InnerProductSpace ENNReal Nat
noncomputable section
open GlobalTheory GlobalTheory.CellDens GlobalTheory.CellDens.LieN

theorem GlobalTheory.CellDens.LieN.Cond.smul {k r : ℕ} {X : Mat k r} (h : Cond k r X) (t : ℝ) : Cond k r ((t : ℂ) • X) := by sorry
