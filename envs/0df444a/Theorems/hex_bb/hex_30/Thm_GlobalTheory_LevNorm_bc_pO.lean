-- Prove2me | Theorems.hex_bb.hex_30.Thm_GlobalTheory_LevNorm_bc_pO
-- name    : GlobalTheory.LevNorm.bc_pO
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T06:36:45.117274+00:00
-- url     : https://prove2.me/theorems/bb3004b4-df10-4d98-904a-552be63d1eb7
-- title:
--   Lev Norm: bc p O
-- statement:
--   The Lev Norm construction uses the bc p O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NormaliserCore.lean#L49-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NormaliserCore.lean#L49-L49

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

theorem GlobalTheory.LevNorm.bc_pO (Q : P) (x : GL (Fin n) S) : bc (Z.O Q).subtype (bc (Z.pO Q) x) = bc (Z.p Q) (bc S.subtype x) := by sorry
