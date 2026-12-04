-- Prove2me | Theorems.hex_d5.hex_23.Thm_GlobalTheory_LowTypeDetermined_inner_dRep
-- name    : GlobalTheory.LowTypeDetermined.inner_dRep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:57:15.213032+00:00
-- url     : https://prove2.me/theorems/d5239dd2-b4bc-58dc-84c5-5d553787c285
-- title:
--   Low Type Determined: inner d Rep
-- statement:
--   The Low Type Determined construction uses the inner d Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultiplicitySpaceEqZeroOfLowestKTypes.lean#L123-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultiplicitySpaceEqZeroOfLowestKTypes.lean#L123-L134

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
import Definitions.hex_97.hex_25.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_SobolevContinuityLowGeneration
import Definitions.hex_62.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicitySpaceEqZeroOfLowestKTypes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff Topology InnerProductSpace
open GlobalTheory GlobalTheory.LowTypeDetermined
open Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GardingVec GlobalTheory.LowTypeRestriction
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Matrix (Fin n) (Fin n) ℂ} {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem GlobalTheory.LowTypeDetermined.inner_dRep (hG : IsUnit G) (hρ : IsURepOn (Formalism.QuantumDeterminants.UH G) ρ) {y w : H} (hy : y ∈ smooth G ρ)
    (hw : w ∈ smooth G ρ) {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ lie G) :
    ⟪y, dRep ρ X w⟫_ℂ = -⟪dRep ρ X y, w⟫_ℂ := by sorry
