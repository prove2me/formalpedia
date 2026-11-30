-- Prove2me | Theorems.hex_a0.hex_40.Thm_GlobalTheory_LevNorm_conj_of_smul
-- name    : GlobalTheory.LevNorm.conj_of_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:28:52.488109+00:00
-- url     : https://prove2.me/theorems/a040549a-5d12-53b9-a9b1-d256b81e1298
-- title:
--   Lev Norm: conj of smul
-- statement:
--   The Lev Norm construction uses the conj of smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NormaliserCore.lean#L144-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NormaliserCore.lean#L144-L155

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_19.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormaliserUnipSymCharPatternStatement
import Definitions.hex_a4.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsScalarMulIntegralOfNormalizesSymmetricLevelStatement
import Definitions.hex_7f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsScalarMulIntegralOfConjIntegralGeneratorsStatement
import Definitions.hex_9f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdjoinRangeGLEqTopMatrixStatement
import Definitions.hex_50.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdjoinUnitaryGroupHermitianLocalEqTopStatement
import Definitions.hex_9e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryScalarMulIntegralLocalToGlobalStatement
import Definitions.hex_6d.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUnitaryIntegralOfSplitPlaceComponentStatement
import Definitions.hex_b1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNormOneWithResiduesAtSplitPlacesStatement
import Definitions.hex_af.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormaliserCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG Formalism.L2.DIV
open GlobalTheory GlobalTheory.LevNorm
variable {A : Type} [CommRing A] {S : Subring A} {P : Type} {k : P → Type} [∀ Q, Field (k Q)] (r : ∀ Q, S →+* k Q)
  (σ : A →+* A) {n : ℕ} (ρ κ : ℕ) (G : GL (Fin n) S) (T : Finset P) (ψ : ∀ Q, AddChar (k Q) ℂ) (a : ∀ Q, Fin n → Fin n → k Q)
variable {r σ ρ κ G T ψ a} (Z : PlaceSys A S P k r)

theorem GlobalTheory.LevNorm.conj_of_smul {R : Type} [CommRing R] {z z' : R} (hz : z * z' = 1) {m x : GL (Fin n) R}
    (h : (m : Matrix (Fin n) (Fin n) R) = z • (x : Matrix (Fin n) (Fin n) R)) (y : GL (Fin n) R) :
    m * y * m⁻¹ = x * y * x⁻¹ ∧ m⁻¹ * y * m = x⁻¹ * y * x := by sorry
