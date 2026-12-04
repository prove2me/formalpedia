-- Prove2me | Theorems.hex_5e.hex_f1.Thm_GlobalTheory_TrivLocusLocal_exists_gen_pull_pull_iff
-- name    : GlobalTheory.TrivLocusLocal.exists_gen_pull_pull_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:59:57.530159+00:00
-- url     : https://prove2.me/theorems/5ef1b011-25bb-5c17-8f65-c37d4c40a147
-- title:
--   Triv Locus Local: exists gen pull pull iff
-- statement:
--   The Triv Locus Local construction uses the exists gen pull pull iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClosedSubschemeRigidifiedBundleTrivialLocu.lean#L16-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClosedSubschemeRigidifiedBundleTrivialLocu.lean#L16-L48

import Mathlib
import Definitions.hex_e6.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenPullComp
import Definitions.hex_2b.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedSubschemeTrivialLocusRigidifiedStatement
import Definitions.hex_f2.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KTrivOfKTrivNonemptyOpenNormalCharZero
import Definitions.hex_42.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGlueRigidifiedLineBundlesCover
import Definitions.hex_41.hex_cd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_SiegelPullbackTransfer_ExistsGenTransfer
import Definitions.hex_49.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedSubschemeRigidifiedBundleTrivialLocu
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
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
open ReciprocityTheory.ChartRestriction.G.Pdiv.PullbackComparison

theorem GlobalTheory.TrivLocusLocal.exists_gen_pull_pull_iff {X Y Z : Scheme.{0}} (N : LB X) (a : Y ⟶ X) (b : Z ⟶ Y) :
    (∃ s : ((N.pull a).pull b).Gen, s.IsGen) ↔ ∃ s : (N.pull (b ≫ a)).Gen, s.IsGen := by sorry
