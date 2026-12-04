-- Prove2me | Theorems.hex_63.hex_4e.Thm_GlobalTheory_PerpInst_form_mulVec
-- name    : GlobalTheory.PerpInst.form_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:13:55.80701+00:00
-- url     : https://prove2.me/theorems/634e46a9-da4b-58fd-883d-f0f144bdc0ef
-- title:
--   Perp Inst: form mul Vec
-- statement:
--   The Perp Inst construction uses the form mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUnitVectorOrthogonalInstanceRankThree.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUnitVectorOrthogonalInstanceRankThree.lean#L26-L28

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_db.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LamXEquivariant
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_24.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianSpacesSameSignatureIsometricStatement
import Definitions.hex_7d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFiniteAdelicPointLatticeEqSelfDualStatement
import Definitions.hex_80.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitVectorOrthogonalInstanceRankThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.AutInhab
noncomputable section
open GlobalTheory GlobalTheory.PerpInst

theorem GlobalTheory.PerpInst.form_mulVec {E : Type} [Field E] [StarRing E] {n : ℕ} (J G : Matrix (Fin n) (Fin n) E)
    (y x : Fin n → E) : star (G *ᵥ y) ⬝ᵥ (J *ᵥ (G *ᵥ x)) = star y ⬝ᵥ ((Gᴴ * J * G) *ᵥ x) := by sorry
