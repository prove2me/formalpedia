-- Prove2me | Theorems.hex_b7.hex_b4.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Chg_DegBlock_isMultiHomog_mul__65f46f5d130b
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Chg_DegBlock_isMultiHomog_mul__65f46f5d130b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:01:18.744017+00:00
-- url     : https://prove2.me/theorems/b7b4a01a-6e1b-554d-aae4-37b4f756256b
-- title:
--   P2 M Global Theory Companion Theory Ar Chg Deg Block is Multi Homog mul  65f46f5d130b: P2 M Global Theory Companion Theory Ar Chg Deg Block is Multi Homog mul  65f46f5d130b
-- statement:
--   The P2 M Global Theory Companion Theory Ar Chg Deg Block is Multi Homog mul  65f46f5d130b construction uses the P2 M Global Theory Companion Theory Ar Chg Deg Block is Multi Homog mul  65f46f5d130b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LogResolutionReindexed.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LogResolutionReindexed.lean#L29-L35

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_5d.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSmoothHermTrivLine
import Definitions.hex_57.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemAbLocusIff
import Definitions.hex_31.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionCompatiblePullbackStatement
import Definitions.hex_7d.hex_bb.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInhab
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_d1.hex_56.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointsGoodStatementStatement
import Definitions.hex_a3.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyReindexedStatement
import Definitions.hex_5b.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicElementHomogRelationStatement
import Definitions.hex_db.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ImplicitRootAnalyticStatement
import Definitions.hex_83.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HomogRelationRatioReindexStatement
import Definitions.hex_a2.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogResolutionReindexed
import Theorems.hex_b1.hex_97.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_isMultiHomog_mul__e45397fb456c
import Theorems.hex_07.hex_36.Thm_P2M_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomog_mul__08bacea3b256

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.Chg
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (pullHerm)
open MvPolynomial GroundTheory.Heights₂.Heights.Inter
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Chg GlobalTheory.CompanionTheory.Ar.Chg.DegBlock
variable {K₀ K : Type} [Fintype K₀] [Fintype K] {J₀ : K₀ → Type} {J : K → Type} [∀ k, Fintype (J₀ k)] [∀ k, Fintype (J k)]

theorem P2M_GlobalTheory_CompanionTheory_Ar_Chg_DegBlock_isMultiHomog_mul__65f46f5d130b {f g : MRing J₀} {a b : K₀ → ℕ} (hf : IsMultiHomog f a) (hg : IsMultiHomog g b) :
    IsMultiHomog (f * g) (a + b) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Chg».«DegBlock».«isMultiHomog_mul'» := P2M_GlobalTheory_CompanionTheory_Ar_Chg_DegBlock_isMultiHomog_mul__65f46f5d130b
