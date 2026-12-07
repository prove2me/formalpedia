-- Prove2me | Theorems.hex_74.hex_4a.Thm_GlobalTheory_AbCoh_rankAtStalk_kaehler_of_locally
-- name    : GlobalTheory.AbCoh.rankAtStalk_kaehler_of_locally
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:45:28.491979+00:00
-- url     : https://prove2.me/theorems/744ab24b-643a-5c9d-9639-c2562dbc5bce
-- title:
--   Ab Coh: rank At Stalk kaehler of locally
-- statement:
--   The Ab Coh construction uses the rank At Stalk kaehler of locally property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeGlobalOneFormsProjectiveRank.lean#L31-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeGlobalOneFormsProjectiveRank.lean#L31-L58

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_a2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeOneFormFrameAndSquareStatement
import Definitions.hex_6b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBaseChangeCompatibleGlobalOneFormsStatement
import Definitions.hex_1a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatibleGlobalOneFormsFiniteProjectiveStatement
import Definitions.hex_c8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeGlobalOneFormsProjectiveRank
import Theorems.hex_e3.hex_79.Thm_GlobalTheory_AugCot_rankAtStalk_kaehler_of_locally

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AbCoh

theorem GlobalTheory.AbCoh.rankAtStalk_kaehler_of_locally {R B : Type} [CommRing R] [CommRing B] [Algebra R B] [Algebra.Smooth R B]
    (g : ℕ) (h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension g) (algebraMap R B))
    (p : PrimeSpectrum B) : Module.rankAtStalk Ω[B⁄R] p = g := by sorry
