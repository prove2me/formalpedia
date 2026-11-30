-- Prove2me | Theorems.hex_8a.hex_64.Thm_GlobalTheory_MirAvg_mirSet_mul
-- name    : GlobalTheory.MirAvg.mirSet_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:55:35.912934+00:00
-- url     : https://prove2.me/theorems/8a647701-ffa5-5cae-8a98-7f483ea6ab95
-- title:
--   Mir Avg: mir Set mul
-- statement:
--   The Mir Avg construction uses the mir Set mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CentralIdempotentMulMirabolicDetAverageEqZero.lean#L108-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CentralIdempotentMulMirabolicDetAverageEqZero.lean#L108-L120

import Mathlib
import Definitions.hex_b5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesKillsAvg
import Definitions.hex_e6.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentOfIrrCharacterOrthogonalCentral
import Definitions.hex_a3.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentMulMirabolicDetAverageEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.MirAvg Polynomial
noncomputable section
open GlobalTheory GlobalTheory.MirAvg

theorem GlobalTheory.MirAvg.mirSet_mul {g : ℕ} [Fact g.Prime] {r : ℕ} (a : Fin r → ZMod g) (b : Bool) (h h' : Gn g r)
    (hh : mirSet a b h) (hh' : mirSet a b h') : mirSet a b (h * h') := by sorry
