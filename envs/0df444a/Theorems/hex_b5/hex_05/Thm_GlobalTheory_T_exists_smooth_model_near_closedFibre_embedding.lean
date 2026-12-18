-- Prove2me | Theorems.hex_b5.hex_05.Thm_GlobalTheory_T_exists_smooth_model_near_closedFibre_embedding
-- name    : GlobalTheory.T.exists_smooth_model_near_closedFibre_embedding
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:22:17.297006+00:00
-- url     : https://prove2.me/theorems/b5054026-ca86-537f-9e93-1409e49399fe
-- title:
--   T: exists smooth model near closed Fibre embedding
-- statement:
--   The T construction uses the exists smooth model near closed Fibre embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmoothModelNearClosedFibreEmbeddingStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmoothModelNearClosedFibreEmbeddingStatement.lean#L10-L11

import Mathlib
import Definitions.hex_ee.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothModelNearClosedFibreEmbedding
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_00.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothModelNearClosedFibreEmbeddingStatement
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

theorem GlobalTheory.T.exists_smooth_model_near_closedFibre_embedding : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], AdmBase R (maximalIdeal R) → ∀ (M : Modif R) (G' : Over M.S) [GrpObj G'] [IsCommMonObj G'], IsSemiAbelian G' → ∀ E : Emb M.π G', ∃ (N : Near M.π G') (fU : N.U.left ⟶ PSpace R E.N) (l : pullback N.U.hom M.π ⟶ E.H.toScheme), l ≫ E.H.ι = N.u ∧ l ≫ E.f = pullback.fst _ _ ≫ fU := by sorry
