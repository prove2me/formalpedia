-- Prove2me | Theorems.hex_51.hex_6d.Thm_GlobalTheory_ModelUniqueChecks_existsUnique_map
-- name    : GlobalTheory.ModelUniqueChecks.existsUnique_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:31:22.730944+00:00
-- url     : https://prove2.me/theorems/516dde77-f654-5178-b787-004f6b193e1e
-- title:
--   Model Unique Checks: exists Unique map
-- statement:
--   The Model Unique Checks construction uses the exists Unique map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/ModuliSurvey/PremisesOfProper.lean#L17-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/ModuliSurvey/PremisesOfProper.lean#L17-L41

import Mathlib
import Definitions.hex_ab.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExtVStatement
import Definitions.hex_40.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabMapIdOfCommonGeneric
import Definitions.hex_01.hex_25.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSabMapOfGroupIso
import Definitions.hex_08.hex_af.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SemiAbelianHomExtendsUniquelyOverDvr
import Definitions.hex_5a.hex_82.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliFiniteSurjectiveOverGenericFamily
import Definitions.hex_62.hex_3f.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_CubeMapTripleProductUnique
import Definitions.hex_42.hex_21.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_PremisesOfProper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ModelUniqueChecks
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.ModelUniqueChecks.existsUnique_map (V K : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K]
    [IsFractionRing V K] (t t' : SAB H (Sp V)) (tK : SAB H (Sp K)) (a : SABMap tK t (spMap (algebraMap V K)))
    (a' : SABMap tK t' (spMap (algebraMap V K))) :
    ∃! ψ : SABMap t t' (𝟙 (Sp V)), a.φ ≫ ψ.φ = a'.φ := by sorry
