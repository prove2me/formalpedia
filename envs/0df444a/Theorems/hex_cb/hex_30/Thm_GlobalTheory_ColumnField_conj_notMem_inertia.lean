-- Prove2me | Theorems.hex_cb.hex_30.Thm_GlobalTheory_ColumnField_conj_notMem_inertia
-- name    : GlobalTheory.ColumnField.conj_notMem_inertia
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:18:07.436495+00:00
-- url     : https://prove2.me/theorems/cb30f6c0-0365-53a6-b5bd-64b79e290e59
-- title:
--   Column Field: conj not Mem inertia
-- statement:
--   The Column Field construction uses the conj not Mem inertia property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ColumnFieldRamificationIdxInEqOne.lean#L10-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ColumnFieldRamificationIdxInEqOne.lean#L10-L31

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_9a.hex_75.Def_Formalism_LocalToGlobal_Columns_BaseHost
import Definitions.hex_70.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColumnFieldRamificationIdxInEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.ColumnField

theorem GlobalTheory.ColumnField.conj_notMem_inertia (D : D7) (X : Fields) (s : Seam D X) (hs : s.Ok) (P : HeightOneSpectrum (𝓞 X.E)) :
    ¬ ∀ x : 𝓞 X.E, X.conjO x - x ∈ P.asIdeal := by sorry
