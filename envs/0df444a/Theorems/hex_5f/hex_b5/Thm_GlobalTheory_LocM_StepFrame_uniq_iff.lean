-- Prove2me | Theorems.hex_5f.hex_b5.Thm_GlobalTheory_LocM_StepFrame_uniq_iff
-- name    : GlobalTheory.LocM.StepFrame.uniq_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:41:38.81876+00:00
-- url     : https://prove2.me/theorems/5fb5dac5-4996-5789-a1f9-2303ea849208
-- title:
--   Step Frame: uniq iff
-- statement:
--   The Step Frame construction uses the uniq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasDROfAllStepsHold.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasDROfAllStepsHold.lean#L17-L22

import Mathlib
import Definitions.hex_15.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EpsZeroCompOfIsTanAtG
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsCommonModOfIsDiag
import Definitions.hex_b0.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepHoldsLocalTangentFramesStatement
import Definitions.hex_48.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDROfAllStepsHold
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
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open GlobalTheory.LocM.MapComp GlobalTheory.LieLocBasis GlobalTheory.ShFam.EigLoc
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.StepFrame

theorem GlobalTheory.LocM.StepFrame.uniq_iff {R N : Type} [CommRing R] [AddCommGroup N] [Module R N] {n : ℕ} (v : Fin n → N) :
    (∀ z : N, ∃! a : Fin n → R, z = ∑ i, a i • v i) ↔ LinearIndependent R v ∧ Submodule.span R (Set.range v) = ⊤ := by sorry
