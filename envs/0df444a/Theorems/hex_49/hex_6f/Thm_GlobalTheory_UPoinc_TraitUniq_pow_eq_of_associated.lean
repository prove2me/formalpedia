-- Prove2me | Theorems.hex_49.hex_6f.Thm_GlobalTheory_UPoinc_TraitUniq_pow_eq_of_associated
-- name    : GlobalTheory.UPoinc.TraitUniq.pow_eq_of_associated
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T00:06:36.020314+00:00
-- url     : https://prove2.me/theorems/496f0414-1255-5d28-b0bf-742a1ce4b741
-- title:
--   Trait Uniq: pow eq of associated
-- statement:
--   The Trait Uniq construction uses the pow eq of associated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraitsOfModuliPointHaveIsomorphicProportionalLat.lean#L22-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraitsOfModuliPointHaveIsomorphicProportionalLat.lean#L22-L36

import Mathlib
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
import Definitions.hex_c7.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonSemiAbelianPullbackTwoUnitaryTraitsStatement
import Definitions.hex_2a.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearUniformisationBaseChangeCompleteDvrStatement
import Definitions.hex_81.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearUniformisationsCharacterIsoAssociatedCoordStatement
import Definitions.hex_53.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitsOfModuliPointHaveIsomorphicProportionalLat
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc Formalism.L2.Pj
open GlobalTheory
open Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.TraitUniq

theorem GlobalTheory.UPoinc.TraitUniq.pow_eq_of_associated {W : Type} [CommRing W] [IsDomain W] {w : W} (hw : Irreducible w) {a b : ℕ}
    (h : Associated (w ^ a) (w ^ b)) : a = b := by sorry
