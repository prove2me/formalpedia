-- Prove2me | Theorems.hex_cf.hex_cb.Thm_GlobalTheory_TrivLocusLocal_exists_closed_triv_local
-- name    : GlobalTheory.TrivLocusLocal.exists_closed_triv_local
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:59:49.481581+00:00
-- url     : https://prove2.me/theorems/cfcbbe46-b90f-5409-bf05-1cf5e331e536
-- title:
--   Triv Locus Local: exists closed triv local
-- statement:
--   The Triv Locus Local construction uses the exists closed triv local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClosedSubschemeRigidifiedBundleTrivialLocu.lean#L54-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClosedSubschemeRigidifiedBundleTrivialLocu.lean#L54-L90

import Mathlib
import Definitions.hex_e6.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenPullComp
import Definitions.hex_2b.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedSubschemeTrivialLocusRigidifiedStatement
import Definitions.hex_f2.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KTrivOfKTrivNonemptyOpenNormalCharZero
import Definitions.hex_42.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGlueRigidifiedLineBundlesCover
import Definitions.hex_41.hex_cd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_SiegelPullbackTransfer_ExistsGenTransfer
import Definitions.hex_49.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedSubschemeRigidifiedBundleTrivialLocu
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc GlobalTheory.TrivLocus
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.TrivLocusLocal

theorem GlobalTheory.TrivLocusLocal.exists_closed_triv_local : ∀ (S : Scheme.{0}) [IsLocallyNoetherian S] (A : Over S) [GrpObj A] (L₀ N : LB A.left), IsAbelianScheme A → L₀.IsLB → Out.RelAmple A L₀ → N.IsLB → Out.Rigidified A N → ∀ x : S, ∃ (U : S.Opens) (Z : Scheme.{0}) (i : Z ⟶ U), x ∈ U ∧ IsClosedImmersion i ∧ ∀ (T : Scheme.{0}) (t : T ⟶ U), TrivCond A N T (t ≫ U.ι) ↔ ∃ z : T ⟶ Z, z ≫ i = t := by sorry
