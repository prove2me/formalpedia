-- Prove2me | Theorems.hex_6d.hex_5a.Thm_GlobalTheory_SumMaj_sz_nonneg
-- name    : GlobalTheory.SumMaj.sz_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:29:30.886149+00:00
-- url     : https://prove2.me/theorems/6d5ab314-e27f-5948-85ec-eb1044627d35
-- title:
--   Sum Maj: sz nonneg
-- statement:
--   The Sum Maj construction uses the sz nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsSummableMajorantRationalVectorsLocallyUnif.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsSummableMajorantRationalVectorsLocallyUnif.lean#L27-L28

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_2e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSummableMajorantRationalVectorsLocallyUnif
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SumMaj
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {N : ℕ}

theorem GlobalTheory.SumMaj.sz_nonneg (u : Fin N → AF F) : 0 ≤ sz u := by sorry
