-- Prove2me | Theorems.hex_a2.hex_af.Thm_GlobalTheory_DetInv_exists_freeForm
-- name    : GlobalTheory.DetInv.exists_freeForm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:12:00.830707+00:00
-- url     : https://prove2.me/theorems/a2af56cd-27f2-5e8c-a25f-4c6b3887ad81
-- title:
--   Det Inv: exists free Form
-- statement:
--   The Det Inv construction uses the exists free Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantFrameComparisonUnit.lean#L18-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantFrameComparisonUnit.lean#L18-L53

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_75.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOfPadic
import Definitions.hex_1a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarActionStatement
import Definitions.hex_8f.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatrixOfIntertwinerStatement
import Definitions.hex_de.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMatrixCompositionUniqueStatement
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrobeniusTwistedFrameStatement
import Definitions.hex_9f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FramePsiCoordinatesPadicStatement
import Definitions.hex_4f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameTransitionPsiMatrixStatement
import Definitions.hex_a6.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantFrameComparisonStatement
import Definitions.hex_3e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantFrameComparisonUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv

theorem GlobalTheory.DetInv.exists_freeForm : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (ε : PreTilt O p), IsPrimitiveRoot (root ε).untilt p → ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ], ∀ (N h : ℕ) , h = Module.finrank ℤ_[p] Λ * N → ∀ (D : Datum ε h Λ) (ψ : RL p O Λ →+* RL p O Λ), IsPsi ψ → Nonempty (FreeForm D N ψ) := by sorry
