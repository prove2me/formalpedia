-- Prove2me | Theorems.hex_90.hex_bf.Thm_GlobalTheory_GaugeEx_nice_field
-- name    : GlobalTheory.GaugeEx.nice_field
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:42:23.304909+00:00
-- url     : https://prove2.me/theorems/90bfff0a-75ac-5a7b-a4eb-1ef9be5f77d0
-- title:
--   Gauge Ex: nice field
-- statement:
--   The Gauge Ex construction uses the nice field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsNiceLocalFieldProductRingInfiniteAdelesComplet.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsNiceLocalFieldProductRingInfiniteAdelesComplet.lean#L44-L45

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_ad.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNiceLocalFieldProductRingInfiniteAdelesComplet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.GaugeEx

theorem GlobalTheory.GaugeEx.nice_field (K : Type) [NormedField K] [CompleteSpace K] (h2 : (2 : K) ≠ 0) : Nice K := by sorry
