-- Prove2me | Theorems.hex_8f.hex_0e.Thm_GlobalTheory_isPotential_contDiffAt_compatChart_base
-- name    : GlobalTheory.isPotential_contDiffAt_compatChart_base
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:20:30.366401+00:00
-- url     : https://prove2.me/theorems/8f0eb8e6-eb87-4102-b4d6-907d59701bde
-- title:
--   Global Theory: is Potential cont Diff At compat Chart base
-- statement:
--   The Global Theory construction uses the is Potential cont Diff At compat Chart base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormAtContinuous.lean#L9-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormAtContinuous.lean#L9-L30

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_3f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormAtContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff Topology
open GlobalTheory

theorem GlobalTheory.isPotential_contDiffAt_compatChart_base {e : ℕ} {X : Type} [TopologicalSpace X]
    (A : FinHolAtlas e X) (P : LocPot X) (hP : IsPotential A P)
    (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (hψ : IsCompatChart A ψ) (x0 : X)
    (z : Fin e → ℂ) (hz : z ∈ ψ.target) (hzx : ψ.symm z ∈ P.U x0) :
    ContDiffAt ℝ ∞ (P.φ x0 ∘ ψ.symm) z := by sorry
