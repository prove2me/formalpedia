-- Prove2me | Theorems.hex_5b.hex_80.Thm_P2M_GlobalTheory_VB_isVB_of_isTorsionFree_and_isSubbundle_sat__55a2c806041e
-- name    : P2M_GlobalTheory_VB_isVB_of_isTorsionFree_and_isSubbundle_sat__55a2c806041e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:07:08.610713+00:00
-- url     : https://prove2.me/theorems/5b80e782-2104-5d36-aad2-c5318a02e168
-- title:
--   P2 M Global Theory VB is VB of is Torsion Free and is Subbundle sat  55a2c806041e: P2 M Global Theory VB is VB of is Torsion Free and is Subbundle sat  55a2c806041e
-- statement:
--   The P2 M Global Theory VB is VB of is Torsion Free and is Subbundle sat  55a2c806041e construction uses the P2 M Global Theory VB is VB of is Torsion Free and is Subbundle sat  55a2c806041e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPrincipalIdealRingStalk.lean#L77-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPrincipalIdealRingStalk.lean#L77-L86

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_a8.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleOfFreeStalksStatement
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_be.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrincipalIdealRingStalk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB
open GlobalTheory.Twist (resM germ_resM)
open GlobalTheory GlobalTheory.VB
variable {X : Scheme.{0}} [IsIntegral X] {F : X.Modules}

theorem P2M_GlobalTheory_VB_isVB_of_isTorsionFree_and_isSubbundle_sat__55a2c806041e : ∀ (k : Type) [Field k] (C : Scheme.{0}) [Algebra k Γ(C, ⊤)] [IsIntegral C], IsSmoothProjCurve k C → (∀ (F : C.Modules) [GlobalTheory.QCoh.IsFiniteQC F], IsTorsionFree F → IsVB F (genRank F)) ∧ ∀ (F G : C.Modules) (i : G ⟶ F) [GlobalTheory.QCoh.IsFiniteQC F], IsSubbundle (satι i) := by sorry

alias «GlobalTheory».«VB».«isVB_of_isTorsionFree_and_isSubbundle_satι» := P2M_GlobalTheory_VB_isVB_of_isTorsionFree_and_isSubbundle_sat__55a2c806041e
