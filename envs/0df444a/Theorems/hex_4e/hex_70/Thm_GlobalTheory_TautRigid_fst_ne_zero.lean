-- Prove2me | Theorems.hex_4e.hex_70.Thm_GlobalTheory_TautRigid_fst_ne_zero
-- name    : GlobalTheory.TautRigid.fst_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T23:39:23.812833+00:00
-- url     : https://prove2.me/theorems/4e701732-7f25-5ae7-8b2d-58ee182b05a6
-- title:
--   Taut Rigid: fst ne zero
-- statement:
--   The Taut Rigid construction uses the fst ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRigidOfBase.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRigidOfBase.lean#L33-L36

import Mathlib
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
import Definitions.hex_b6.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfIsPartOfBasisBalFormsOfMem
import Definitions.hex_81.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRigidOfBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TautRigid

theorem GlobalTheory.TautRigid.fst_ne_zero {k : Type} [Field k] (x : (DualNumber k)ˣ) : (x : DualNumber k).fst ≠ 0 := by sorry
