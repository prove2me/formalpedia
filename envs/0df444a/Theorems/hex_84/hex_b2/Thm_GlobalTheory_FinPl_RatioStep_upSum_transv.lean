-- Prove2me | Theorems.hex_84.hex_b2.Thm_GlobalTheory_FinPl_RatioStep_upSum_transv
-- name    : GlobalTheory.FinPl.RatioStep.upSum_transv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T06:04:38.820605+00:00
-- url     : https://prove2.me/theorems/84b2e03c-8712-541b-b3a2-2f40172ee974
-- title:
--   Ratio Step: up Sum transv
-- statement:
--   The Ratio Step construction uses the up Sum transv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TorusEntryRatioIntegralAtUnramifiedPlace.lean#L92-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TorusEntryRatioIntegralAtUnramifiedPlace.lean#L92-L114

import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_31.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SpecialLinearGeneratedByTransvections
import Definitions.hex_d3.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeStabilizersFixWeilVacuumOnPlaceSeStatement
import Definitions.hex_4a.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittLeviTransvectionMemCompactAtPlaceStatement
import Definitions.hex_70.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeLineRatioTransportOfColumnsCarryLinesStatement
import Definitions.hex_bc.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralOfKeepsSelfDualLatticeLineColonStatement
import Definitions.hex_65.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TorusEntryRatioIntegralAtUnramifiedPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing GlobalTheory.FinPl
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (compFin ExtUnramAt CharUnramAt)
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.RatioStep
variable {D : D7}

theorem GlobalTheory.FinPl.RatioStep.upSum_transv {ρ : ℕ} {i j : Fin ρ} (hij : i ≠ j) (hj : j.1 = i.1 + 1) (c : AE D) :
    upSum (GlobalTheory.GLGen.transvGL hij c : GL (Fin ρ) (AE D)).1 = c := by sorry
