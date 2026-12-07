-- Prove2me | Theorems.hex_90.hex_68.Thm_GlobalTheory_CanonLB_spMap_fst_surjective_field
-- name    : GlobalTheory.CanonLB.spMap_fst_surjective_field
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:23:24.0238+00:00
-- url     : https://prove2.me/theorems/9068d687-6743-575c-817c-fa0a1cc55dfd
-- title:
--   Canon LB: sp Map fst surjective field
-- statement:
--   The Canon LB construction uses the sp Map fst surjective field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroTangentOfJacobianDerivsVanish.lean#L77-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroTangentOfJacobianDerivsVanish.lean#L77-L95

import Mathlib
import Definitions.hex_20.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKSIffKsRel
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_79.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroTangentOfJacobianDerivsVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CechPic GlobalTheory.TangentOrigin GlobalTheory.Vanishing GlobalTheory.CompHS
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.FlagTan (dimFlag psiSet TIx IsTanFrame)
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CanonLB
open TopForm
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)

theorem GlobalTheory.CanonLB.spMap_fst_surjective_field (F : Type) [Field F] :
    Function.Surjective (spMap (TrivSqZeroExt.fstHom F F F).toRingHom) := by sorry
