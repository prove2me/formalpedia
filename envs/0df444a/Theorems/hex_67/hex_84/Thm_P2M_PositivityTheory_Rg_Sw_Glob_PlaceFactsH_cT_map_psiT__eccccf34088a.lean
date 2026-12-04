-- Prove2me | Theorems.hex_67.hex_84.Thm_P2M_PositivityTheory_Rg_Sw_Glob_PlaceFactsH_cT_map_psiT__eccccf34088a
-- name    : P2M_PositivityTheory_Rg_Sw_Glob_PlaceFactsH_cT_map_psiT__eccccf34088a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:56:52.304822+00:00
-- url     : https://prove2.me/theorems/67848e03-9437-56dc-9722-915aacf9c6fb
-- title:
--   P2 M Positivity Theory Rg Sw Glob Place Facts H c T map psi T  eccccf34088a: P2 M Positivity Theory Rg Sw Glob Place Facts H c T map psi T  eccccf34088a
-- statement:
--   The P2 M Positivity Theory Rg Sw Glob Place Facts H c T map psi T  eccccf34088a construction uses the P2 M Positivity Theory Rg Sw Glob Place Facts H c T map psi T  eccccf34088a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/PlaceFacts.lean#L108-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/PlaceFacts.lean#L108-L112

import Definitions.hex_00.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_FourierZeroN
import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
import Definitions.hex_a8.hex_82.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_PlaceFacts
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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

theorem P2M_PositivityTheory_Rg_Sw_Glob_PlaceFactsH_cT_map_psiT__eccccf34088a (τ : D.what₂.Tau) {a : ℕ} (M : Mx D a a) :
    (Formalism.UG.cT (sigR (AF D.host.F) D.sp.cm.sig) M).map (Formalism.IndefR.Eqv.psiT D τ) = (M.map (Formalism.IndefR.Eqv.psiT D τ))ᴴ := by sorry

alias «PositivityTheory».«Rg».«Sw».«Glob».«PlaceFactsH».«cT_map_psiT'» := P2M_PositivityTheory_Rg_Sw_Glob_PlaceFactsH_cT_map_psiT__eccccf34088a
