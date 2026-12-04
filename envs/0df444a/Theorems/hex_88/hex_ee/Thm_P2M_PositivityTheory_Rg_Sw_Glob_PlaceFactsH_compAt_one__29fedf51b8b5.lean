-- Prove2me | Theorems.hex_88.hex_ee.Thm_P2M_PositivityTheory_Rg_Sw_Glob_PlaceFactsH_compAt_one__29fedf51b8b5
-- name    : P2M_PositivityTheory_Rg_Sw_Glob_PlaceFactsH_compAt_one__29fedf51b8b5
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:57:29.754527+00:00
-- url     : https://prove2.me/theorems/88ee3bac-1314-550c-a1d7-6f84f5c87657
-- title:
--   P2 M Positivity Theory Rg Sw Glob Place Facts H comp At one  29fedf51b8b5: P2 M Positivity Theory Rg Sw Glob Place Facts H comp At one  29fedf51b8b5
-- statement:
--   The P2 M Positivity Theory Rg Sw Glob Place Facts H comp At one  29fedf51b8b5 construction uses the P2 M Positivity Theory Rg Sw Glob Place Facts H comp At one  29fedf51b8b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/PlaceFacts.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/PlaceFacts.lean#L41-L43

import Definitions.hex_00.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_FourierZeroN
import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
import Definitions.hex_a8.hex_82.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_PlaceFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC Formalism.MainNotions.StandardLattice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
variable {D : D7} {n : ℕ}
open PositivityTheory.Rg.Sw.Glob.PlaceFactsH

theorem P2M_PositivityTheory_Rg_Sw_Glob_PlaceFactsH_compAt_one__29fedf51b8b5 {θ : InfFam D} (hθ : IsInfFam θ) (τ : D.what₂.Tau) {a : ℕ} :
    compAt θ τ (1 : Mx D a a) = 1 := by sorry

alias «PositivityTheory».«Rg».«Sw».«Glob».«PlaceFactsH».«compAt_one'» := P2M_PositivityTheory_Rg_Sw_Glob_PlaceFactsH_compAt_one__29fedf51b8b5
