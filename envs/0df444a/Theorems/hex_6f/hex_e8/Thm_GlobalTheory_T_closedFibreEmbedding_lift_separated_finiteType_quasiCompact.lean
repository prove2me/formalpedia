-- Prove2me | Theorems.hex_6f.hex_e8.Thm_GlobalTheory_T_closedFibreEmbedding_lift_separated_finiteType_quasiCompact
-- name    : GlobalTheory.T.closedFibreEmbedding_lift_separated_finiteType_quasiCompact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:39:46.92827+00:00
-- url     : https://prove2.me/theorems/6fe824fd-c871-574c-b7c9-f6a898999e07
-- title:
--   T: closed Fibre Embedding lift separated finite Type quasi Compact
-- statement:
--   The T construction uses the closed Fibre Embedding lift separated finite Type quasi Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedFibreEmbeddingLiftSeparatedFiniteTypeQuasiStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedFibreEmbeddingLiftSeparatedFiniteTypeQuasiStatement.lean#L11-L12

import Mathlib
import Definitions.hex_3d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFibreEmbeddingLiftSeparatedFiniteTypeQuasi
import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_95.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFibreEmbeddingLiftSeparatedFiniteTypeQuasiStatement
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.closedFibreEmbedding_lift_separated_finiteType_quasiCompact : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], AdmBase R (maximalIdeal R) → ∀ (M : Modif R) (G' : Over M.S) [GrpObj G'] [IsCommMonObj G'], IsSemiAbelian G' → ∀ E : Emb M.π G', IsSeparated (pullback.lift E.f (E.H.ι ≫ G'.hom) E.f_over) ∧ LocallyOfFiniteType (pullback.lift E.f (E.H.ι ≫ G'.hom) E.f_over) ∧ QuasiCompact (pullback.lift E.f (E.H.ι ≫ G'.hom) E.f_over) := by sorry
