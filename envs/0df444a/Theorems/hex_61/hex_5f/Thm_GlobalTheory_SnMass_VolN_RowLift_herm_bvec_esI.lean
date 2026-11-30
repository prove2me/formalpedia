-- Prove2me | Theorems.hex_61.hex_5f.Thm_GlobalTheory_SnMass_VolN_RowLift_herm_bvec_esI
-- name    : GlobalTheory.SnMass.VolN.RowLift.herm_bvec_esI
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:02:20.046708+00:00
-- url     : https://prove2.me/theorems/615f82f9-7278-56cb-af34-2c905238530c
-- title:
--   Row Lift: herm bvec es I
-- statement:
--   The Row Lift construction uses the herm bvec es I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LiftRowMiddleSpaceIntegralPoint.lean#L46-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LiftRowMiddleSpaceIntegralPoint.lean#L46-L58

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_ac.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowEmbeddingMemIntegralOrthogonalGroupStatement
import Definitions.hex_9b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowIsometryEntriesInModelCoordinates
import Definitions.hex_32.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentAntidiagonalMemSkewLattice
import Definitions.hex_ed.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FormallyUnramifiedRingOfIntegersIffDifferentIdea
import Definitions.hex_ac.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DisjointSpanPerpLat
import Definitions.hex_8a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LiftRowMiddleSpaceIntegralPoint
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
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.RowLift

theorem GlobalTheory.SnMass.VolN.RowLift.herm_bvec_esI (k r : ℕ) (c : Fin r) (v : Fin (2 * r + k + 1) → ℂ) :
    herm (Hpk k r) (bvec (esI k r c)) v = star (v (eI k r c)) := by sorry
