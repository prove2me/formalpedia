-- Prove2me | Theorems.hex_ca.hex_77.Thm_GlobalTheory_StdReps_exists_idem
-- name    : GlobalTheory.StdReps.exists_idem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:47:47.541103+00:00
-- url     : https://prove2.me/theorems/ca777cc6-2013-5eec-9193-7eb92c83af33
-- title:
--   Std Reps: exists idem
-- statement:
--   The Std Reps construction uses the exists idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsUnitaryCarries.lean#L121-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsUnitaryCarries.lean#L121-L145

import Mathlib
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_a3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_StrongApproximationUnitaryCongruence
import Definitions.hex_d6.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardDeterminantUnit
import Definitions.hex_5f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitaryCarries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.StdReps
open Formalism.L2.Col Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [StarRing E]

theorem GlobalTheory.StdReps.exists_idem {ST : Finset (HeightOneSpectrum (𝓞 E))} (hST : GlobalTheory.IndefiniteRowSideFullHecke.StandardDeterminantUnit.SplitNonConj ST)
    {P : HeightOneSpectrum (𝓞 E)} (hP : P ∈ ST) :
    ∃ e : ℕ → E, Tendsto (fun k => abv P (e k - 1)) atTop (𝓝 0) ∧
      (∀ Q ∈ ST, Q ≠ P → Tendsto (fun k => abv Q (e k)) atTop (𝓝 0)) ∧
      ∀ Q ∈ ST, Tendsto (fun k => abv Q (star (e k))) atTop (𝓝 0) := by sorry
