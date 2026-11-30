-- Prove2me | Theorems.hex_c1.hex_b5.Thm_GlobalTheory_CongTrans_series_ord
-- name    : GlobalTheory.CongTrans.series_ord
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T07:21:32.313024+00:00
-- url     : https://prove2.me/theorems/c1b55ad8-49bf-529f-b215-69e88216c0fe
-- title:
--   Cong Trans: series ord
-- statement:
--   The Cong Trans construction uses the series ord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CongruentOneMatricesTransitiveNearHermitian.lean#L120-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CongruentOneMatricesTransitiveNearHermitian.lean#L120-L149

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_59.hex_23.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermLat
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsPrincipalIdealRingOfHenselian
import Definitions.hex_43.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CongruentOneMatricesTransitiveNearHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL MeasureTheory
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.CongTrans
open GlobalTheory.UnramOrder
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
variable [IsNonarchimedeanLocalField F]
variable [CharZero F] (L : LocE F E)

theorem GlobalTheory.CongTrans.series_ord {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) (a : ℕ → E) (ha : ∀ k, a k ∈ L.O) :
    ∃ l : E, ∀ n, ∃ w ∈ L.O,
      l = ∑ k ∈ Finset.range n, algebraMap F E ϖ ^ k * a k + algebraMap F E ϖ ^ n * w := by sorry
