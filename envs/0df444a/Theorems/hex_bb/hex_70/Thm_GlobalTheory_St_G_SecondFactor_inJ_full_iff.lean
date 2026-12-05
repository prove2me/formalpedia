-- Prove2me | Theorems.hex_bb.hex_70.Thm_GlobalTheory_St_G_SecondFactor_inJ_full_iff
-- name    : GlobalTheory.St.G.SecondFactor.inJ_full_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:16:48.748961+00:00
-- url     : https://prove2.me/theorems/bb702c9d-86c4-5279-bf0d-67f16c632985
-- title:
--   Second Factor: in J full iff
-- statement:
--   The Second Factor construction uses the in J full iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalFrameSecondFactorReversedDualBasis.lean#L224-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalFrameSecondFactorReversedDualBasis.lean#L224-L233

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_a0.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceLatticeComponents
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicProperties
import Definitions.hex_9e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FirstComponentsBasisLocalLatticeSplitStatement
import Definitions.hex_6a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLocalLevelUnitriangularIffStatement
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvUpperUnitriangularSuperdiagNegStatement
import Definitions.hex_68.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalFrameSecondFactorReversedDualBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open GlobalTheory GlobalTheory.St GlobalTheory.St.G
open GlobalTheory.St.G.SecondFactor

theorem GlobalTheory.St.G.SecondFactor.inJ_full_iff {k : Type} [Field k] {n : ℕ} (t : ℕ) (X : Matrix (Fin n) (Fin n) k) :
    InJ n t n false X ↔ ((∀ x y : Fin n, y < x → X x y = 0) ∧ ∀ x, X x x = 1) := by sorry
