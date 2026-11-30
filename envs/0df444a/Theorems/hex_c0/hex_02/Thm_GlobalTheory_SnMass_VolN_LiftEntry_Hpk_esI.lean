-- Prove2me | Theorems.hex_c0.hex_02.Thm_GlobalTheory_SnMass_VolN_LiftEntry_Hpk_esI
-- name    : GlobalTheory.SnMass.VolN.LiftEntry.Hpk_esI
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:01:08.120126+00:00
-- url     : https://prove2.me/theorems/c00262c1-e6a4-5bf9-ab3d-f9259eb0e469
-- title:
--   Lift Entry: Hpk es I
-- statement:
--   The Lift Entry construction uses the Hpk es I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIntegralUnipotentLiftEntry.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIntegralUnipotentLiftEntry.lean#L20-L23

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

theorem GlobalTheory.SnMass.VolN.LiftEntry.Hpk_esI {k r : ℕ} (b : Fin r) (j : Fin (2 * r + k + 1)) :
    Hpk k r (esI k r b) j = if j = eI k r b then 1 else 0 := by sorry
