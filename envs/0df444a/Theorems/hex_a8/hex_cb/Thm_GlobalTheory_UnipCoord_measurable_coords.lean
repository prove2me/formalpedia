-- Prove2me | Theorems.hex_a8.hex_cb.Thm_GlobalTheory_UnipCoord_measurable_coords
-- name    : GlobalTheory.UnipCoord.measurable_coords
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:17:58.662703+00:00
-- url     : https://prove2.me/theorems/a8cb6c50-53cd-55d5-be76-2bb09c37e33c
-- title:
--   Unip Coord: measurable coords
-- statement:
--   The Unip Coord construction uses the measurable coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMapEntriesHaarUnitriangularEqSmulPi.lean#L196-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMapEntriesHaarUnitriangularEqSmulPi.lean#L196-L197

import Mathlib
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_0a.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMapEntriesHaarUnitriangularEqSmulPi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.CuspRep MeasureTheory
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.UnipCoord
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [MeasurableSpace R] [BorelSpace R]
  [SecondCountableTopology R] {n : ℕ} [MeasurableSpace (GL (Fin n) R)] [BorelSpace (GL (Fin n) R)]

theorem GlobalTheory.UnipCoord.measurable_coords : Measurable (coords : GlobalTheory.SmGL.unipB R (Fin n) → Pos n → R) := by sorry
