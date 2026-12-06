-- Prove2me | Theorems.hex_da.hex_84.Thm_GlobalTheory_VB_IsTorsionFree_isTorsionFree_stalk
-- name    : GlobalTheory.VB.IsTorsionFree.isTorsionFree_stalk
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:06:00.529046+00:00
-- url     : https://prove2.me/theorems/da84bcd3-6066-5afb-be22-e56e7fbaae57
-- title:
--   Is Torsion Free: is Torsion Free stalk
-- statement:
--   The Is Torsion Free construction uses the is Torsion Free stalk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPrincipalIdealRingStalk.lean#L19-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPrincipalIdealRingStalk.lean#L19-L36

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

theorem GlobalTheory.VB.IsTorsionFree.isTorsionFree_stalk (h : IsTorsionFree F) (x : X) :
    Module.IsTorsionFree (X.presheaf.stalk x) (F.presheaf.stalk x :) := by sorry
