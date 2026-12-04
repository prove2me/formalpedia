-- Prove2me | Theorems.hex_81.hex_09.Thm_GlobalTheory_IsomLift_mem_act
-- name    : GlobalTheory.IsomLift.mem_act
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T18:23:04.967394+00:00
-- url     : https://prove2.me/theorems/81099801-ef20-5f04-a319-2b3049417f4b
-- title:
--   Isom Lift: mem act
-- statement:
--   The Isom Lift construction uses the mem act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsLiftHermitianIsometryModLevelSelfDual.lean#L126-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsLiftHermitianIsometryModLevelSelfDual.lean#L126-L128

import Mathlib
import Definitions.hex_6c.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaSpanAdjoint
import Definitions.hex_a7.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAdelicUnitaryTranslateStandardLattice
import Definitions.hex_8c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTautologicalMarking
import Definitions.hex_78.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLiftHermitianIsometryModLevelSelfDual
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
open GlobalTheory GlobalTheory.IsomLift
open NumberField Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
omit [NumberField E] [IsCMField E]

theorem GlobalTheory.IsomLift.mem_act (g : Matrix (Fin n) (Fin n) E) (Λ : GenLat E n) (v' : Fin n → E) :
    v' ∈ (actLat g Λ).La ↔ ∃ v ∈ Λ.La, g.mulVec v = v' := by sorry
