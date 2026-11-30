-- Prove2me | Theorems.hex_d4.hex_d6.Thm_GlobalTheory_Dec_SchurTotal_rel_dense
-- name    : GlobalTheory.Dec.SchurTotal.rel_dense
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:45:02.019402+00:00
-- url     : https://prove2.me/theorems/d4d6f69a-4d06-507e-b6ea-aea7844a2165
-- title:
--   Schur Total: rel dense
-- statement:
--   The Schur Total construction uses the rel dense property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsFdegGOfTotal.lean#L135-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsFdegGOfTotal.lean#L135-L195

import Mathlib
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_25.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFdegGOfTotal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.SchurTotal
open Filter Topology
variable {G : Type} [MeasurableSpace G] (μ : Measure G) {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (σ : G → (H →L[ℂ] H)) (d : ℝ)

theorem GlobalTheory.Dec.SchurTotal.rel_dense (hd : 0 < d) (T : Set H) (hT : Dense T)
    (hm : ∀ v w : H, Measurable fun g => ⟪w, σ g v⟫_ℂ)
    (h : ∀ v ∈ T, ∀ w ∈ T, ∀ v' ∈ T, ∀ w' ∈ T, Rel μ σ d v w v' w') (v w v' w' : H) :
    Rel μ σ d v w v' w' := by sorry
