-- Prove2me | Theorems.hex_68.hex_2d.Thm_GlobalTheory_KTypeSteps_kSpan_le_ker
-- name    : GlobalTheory.KTypeSteps.kSpan_le_ker
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T17:47:22.221337+00:00
-- url     : https://prove2.me/theorems/682d6997-99f0-4394-b018-3bb32a042750
-- title:
--   KType Steps: k Span le ker
-- statement:
--   The KType Steps construction uses the k Span le ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/KtypesWithinSteps.lean#L37-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/KtypesWithinSteps.lean#L37-L44

import Mathlib
import Definitions.hex_39.hex_20.Def_Formalism_RealPlaceAnalysis_StatementU
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_15.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KtypesWithinSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.KTypeSteps
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {n : ℕ}

theorem GlobalTheory.KTypeSteps.kSpan_le_ker {ε : Fin n → Bool} {E : Fin n → Fin n → Module.End ℂ V}
    (hg : GlRel E) (hu : IsUnitary ε E) {μ ν : Fin n → ℝ} {x y : V}
    (hx : KHighest ε E μ x) (hy : KHighest ε E ν y) (hne : μ ≠ ν) :
    kSpan ε E y ≤ LinearMap.ker (innerₛₗ ℂ x) := by sorry
