-- Prove2me | Theorems.hex_65.hex_b6.Thm_GlobalTheory_DI_lifted_stalkMap_germ_appLE
-- name    : GlobalTheory.DI.lifted_stalkMap_germ_appLE
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:59:01.183847+00:00
-- url     : https://prove2.me/theorems/65b65f84-0738-5d30-90e1-8dfaf22682cf
-- title:
--   DI: lifted stalk Map germ app LE
-- statement:
--   The DI construction uses the lifted stalk Map germ app LE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/LiftedStalkMapGermAppLE.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/LiftedStalkMapGermAppLE.lean#L21-L27

import Mathlib
import Definitions.hex_34.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLifted
import Definitions.hex_13.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtCoord
import Definitions.hex_17.hex_5f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_ModPSquaredStalkSurjective
import Definitions.hex_7e.hex_75.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_EtaleCoordinatesFlatLiftStatement
import Definitions.hex_cf.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_LocalRingImageStalkMap
import Definitions.hex_ed.hex_04.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_ExistsFrobeniusLiftStalk
import Definitions.hex_96.hex_25.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_SncChartEquationsDifferUnit
import Definitions.hex_ca.hex_34.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_FrobeniusLiftUnitTimesCoord
import Definitions.hex_b7.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogLiftPpZero
import Definitions.hex_3b.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogLiftOfUnitMemMap
import Definitions.hex_4d.hex_41.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_LiftedStalkMapGermAppLE
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
open CategoryTheory AlgebraicGeometry TopologicalSpace GlobalTheory GlobalTheory.DI GlobalTheory.LogDR GlobalTheory.LogPair GlobalTheory.Cartier ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.DI

theorem GlobalTheory.DI.lifted_stalkMap_germ_appLE {Y Z : Scheme.{0}} (f : Z ⟶ Y) (W : Y.Opens) (W' : Z.Opens)
    (h : W' ≤ f ⁻¹ᵁ W) (z : Z) (hz : z ∈ W') (s : Γ(Y, W)) :
    (f.stalkMap z).hom ((Y.presheaf.germ W (f z) (h hz)).hom s) =
      (Z.presheaf.germ W' z hz).hom ((f.appLE W W' h).hom s) := by sorry
