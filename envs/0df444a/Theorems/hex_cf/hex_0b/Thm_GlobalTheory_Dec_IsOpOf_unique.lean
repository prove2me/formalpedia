-- Prove2me | Theorems.hex_cf.hex_0b.Thm_GlobalTheory_Dec_IsOpOf_unique
-- name    : GlobalTheory.Dec.IsOpOf.unique
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:46:49.990087+00:00
-- url     : https://prove2.me/theorems/cf0b1c06-46db-4030-8bbc-7870b2997884
-- title:
--   Is Op Of: unique
-- statement:
--   The Is Op Of construction uses the unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/HermitianFormUnitaryOneOne.lean#L99-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/HermitianFormUnitaryOneOne.lean#L99-L104

import Mathlib
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PosPartUnitaryMul
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Dec

theorem GlobalTheory.Dec.IsOpOf.unique {G H : Type} [MeasurableSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {μ : Measure G} {π : G → (H →L[ℂ] H)} {φ : G → ℂ} {T T' : H →L[ℂ] H}
    (h : IsOpOf μ π φ T) (h' : IsOpOf μ π φ T') : T = T' := by sorry
