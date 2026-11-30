-- Prove2me | Theorems.hex_c2.hex_0a.Thm_GlobalTheory_CM_ExSt_existsUnique_point
-- name    : GlobalTheory.CM.ExSt.existsUnique_point
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:34:08.18155+00:00
-- url     : https://prove2.me/theorems/c20a74e7-d058-5c7d-beb9-cb31b378607f
-- title:
--   Ex St: exists Unique point
-- statement:
--   The Ex St construction uses the exists Unique point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PrincipalLattices/ExistsPrincipalLattice.lean#L77-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PrincipalLattices/ExistsPrincipalLattice.lean#L77-L88

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_60.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsEmptyCmLatZero
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_64.hex_0b.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ExistsPrincipalLattice
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CM
open GlobalTheory.CM.ExSt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CM.ExSt.existsUnique_point {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) {B : SAB H (Sp (𝓞 K))}
    {t₀ : SAB H (Sp K)} (m' : SABMap t₀ B (spMap (algebraMap (𝓞 K) K)))
    (w : Over.mk (spMap (σ.comp (algebraMap (𝓞 K) K))) ⟶ B.G) :
    ∃! x : Sp ℂ ⟶ t₀.G.left, x ≫ t₀.G.hom = spMap σ ∧ x ≫ m'.φ = w.left := by sorry
