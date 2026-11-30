-- Prove2me | Theorems.hex_b8.hex_98.Thm_GlobalTheory_SnMass_VolN_LiftEntry_esI_ne_eI
-- name    : GlobalTheory.SnMass.VolN.LiftEntry.esI_ne_eI
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:00:59.779283+00:00
-- url     : https://prove2.me/theorems/b898198f-819d-58c7-8b2f-6769a09a11b8
-- title:
--   Lift Entry: es I ne e I
-- statement:
--   The Lift Entry construction uses the es I ne e I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIntegralUnipotentLiftEntry.lean#L39-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIntegralUnipotentLiftEntry.lean#L39-L39

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_21.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualTupleIdealsCastAdd
import Definitions.hex_ac.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowEmbeddingMemIntegralOrthogonalGroupStatement
import Definitions.hex_09.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowIsometryEntriesInModelCoordinatesStatement
import Definitions.hex_7c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegralUnipotentLiftEntry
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
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.LiftEntry

theorem GlobalTheory.SnMass.VolN.LiftEntry.esI_ne_eI {k r : ℕ} (a b : Fin r) : esI k r a ≠ eI k r b := by sorry
