-- Prove2me | Theorems.hex_95.hex_b4.Thm_GlobalTheory_CellDec_isCompact_unip_entries_mem
-- name    : GlobalTheory.CellDec.isCompact_unip_entries_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:40:58.135358+00:00
-- url     : https://prove2.me/theorems/95b4c02b-f632-567e-8036-110287bdaba7
-- title:
--   Cell Dec: is Compact unip entries mem
-- statement:
--   The Cell Dec construction uses the is Compact unip entries mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCompactAdelicUnitriangularEntriesMemCompact.lean#L10-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCompactAdelicUnitriangularEntriesMemCompact.lean#L10-L72

import Mathlib
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_4d.hex_84.Def_GroundTheory_GlobalFields_Adele_IntegersLattice
import Definitions.hex_ed.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCompactAdelicUnitriangularEntriesMemCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.CuspRep MeasureTheory
open GlobalTheory GlobalTheory.CellDec

theorem GlobalTheory.CellDec.isCompact_unip_entries_mem :
    ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (C : Set (Ad E)), IsCompact C →
    IsCompact {g : GA E n | g ∈ GlobalTheory.CellDec.NA E n ∧ ∀ i j : Fin n, i < j → (g : Matrix (Fin n) (Fin n) (Ad E)) i j ∈ C} := by sorry
