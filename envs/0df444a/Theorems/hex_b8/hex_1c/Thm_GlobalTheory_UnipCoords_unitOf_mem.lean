-- Prove2me | Theorems.hex_b8.hex_1c.Thm_GlobalTheory_UnipCoords_unitOf_mem
-- name    : GlobalTheory.UnipCoords.unitOf_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:14:05.662129+00:00
-- url     : https://prove2.me/theorems/b81c9ac9-4133-5651-bd2f-2f0d1510dd97
-- title:
--   Unip Coords: unit Of mem
-- statement:
--   The Unip Coords construction uses the unit Of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUpperUnitriangularEntriesHomeomorph.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUpperUnitriangularEntriesHomeomorph.lean#L31-L37

import Mathlib
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_1d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUpperUnitriangularEntriesHomeomorph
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
open GlobalTheory GlobalTheory.UnipCoords
variable (R : Type) [CommRing R] (n : ℕ)

theorem GlobalTheory.UnipCoords.unitOf_mem (x : {p : Fin n × Fin n // p.1 < p.2} → R) :
    unitOf R n x ∈ GlobalTheory.SmGL.unipB R (Fin n) := by sorry
