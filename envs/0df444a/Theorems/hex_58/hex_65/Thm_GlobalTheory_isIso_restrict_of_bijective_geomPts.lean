-- Prove2me | Theorems.hex_58.hex_65.Thm_GlobalTheory_isIso_restrict_of_bijective_geomPts
-- name    : GlobalTheory.isIso_restrict_of_bijective_geomPts
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:28:45.213518+00:00
-- url     : https://prove2.me/theorems/5865d88c-62f4-408b-8371-f54b93e29109
-- title:
--   Global Theory: is Iso restrict of bijective geom Pts
-- statement:
--   The Global Theory construction uses the is Iso restrict of bijective geom Pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenIsoOfBijectiveGeom.lean#L80-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenIsoOfBijectiveGeom.lean#L80-L122

import Mathlib
import Definitions.hex_ce.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegrallyClosedInFractionFieldPowerSeries
import Definitions.hex_d7.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenIsoOfBijectiveGeom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open GlobalTheory
open GeomBijIso

theorem GlobalTheory.isIso_restrict_of_bijective_geomPts : ∀ (K : Type) [Field K] [CharZero K] (X T : Scheme.{0})
    [IsIntegral X] [IsIntegral T] (f : X ⟶ T) (q : T ⟶ Spec (.of K)), LocallyOfFiniteType f →
    LocallyQuasiFinite f → IsSeparated f → QuasiCompact f →
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ T),
      ∃! x : Spec (.of Ω) ⟶ X, x ≫ f = t) → ∃ U : T.Opens, Nonempty U ∧ IsIso (f ∣_ U) := by sorry
