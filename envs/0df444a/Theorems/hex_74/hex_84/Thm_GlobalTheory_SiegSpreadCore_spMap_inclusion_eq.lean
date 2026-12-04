-- Prove2me | Theorems.hex_74.hex_84.Thm_GlobalTheory_SiegSpreadCore_spMap_inclusion_eq
-- name    : GlobalTheory.SiegSpreadCore.spMap_inclusion_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:59:54.421632+00:00
-- url     : https://prove2.me/theorems/74844f75-977c-5071-ab11-4eeb6d7f920d
-- title:
--   Sieg Spread Core: sp Map inclusion eq
-- statement:
--   The Sieg Spread Core construction uses the sp Map inclusion eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelPullbackSpreadsToIntermediateSubring.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelPullbackSpreadsToIntermediateSubring.lean#L23-L25

import Mathlib
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_f5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIdCompCancel
import Definitions.hex_c1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelObjectPullbackExistsAndPrincipal
import Definitions.hex_02.hex_54.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPrincipalObjectDescendsLargeSubfield
import Definitions.hex_4f.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeIsoSpreadsToSubringStatement
import Definitions.hex_2b.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackCompSpreadToSubringStatement
import Definitions.hex_c6.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LbIsoSpreadStatement
import Definitions.hex_05.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelLevelSectionsSpreadToSubringStatement
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPullbackSpreadsToIntermediateSubring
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
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.SiegSpreadCore

theorem GlobalTheory.SiegSpreadCore.spMap_inclusion_eq {S : Type} [CommRing S] {R₀ R₁ R₂ : Subring S} (h₁ : R₀ ≤ R₁) (h₂ : R₁ ≤ R₂) (h : R₀ ≤ R₂) :
    spMap (Subring.inclusion h) = spMap (Subring.inclusion h₂) ≫ spMap (Subring.inclusion h₁) := by sorry
