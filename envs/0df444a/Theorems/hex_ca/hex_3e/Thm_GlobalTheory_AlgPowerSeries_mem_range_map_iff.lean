-- Prove2me | Theorems.hex_ca.hex_3e.Thm_GlobalTheory_AlgPowerSeries_mem_range_map_iff
-- name    : GlobalTheory.AlgPowerSeries.mem_range_map_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:38:44.501517+00:00
-- url     : https://prove2.me/theorems/ca3e02fb-eed9-4932-a4ef-733712935a48
-- title:
--   Alg Power Series: mem range map iff
-- statement:
--   The Alg Power Series construction uses the mem range map iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EisensteinAlgebraicPowerSeriesCoeffClosure.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EisensteinAlgebraicPowerSeriesCoeffClosure.lean#L13-L20

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_78.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinAlgebraicPowerSeriesCoeffClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
open GlobalTheory GlobalTheory.AlgPowerSeries

theorem GlobalTheory.AlgPowerSeries.mem_range_map_iff {L : Type} [CommRing L] (B : Subring L) (f : PowerSeries L) :
    f ∈ (PowerSeries.map B.subtype).range ↔ ∀ k, PowerSeries.coeff k f ∈ B := by sorry
