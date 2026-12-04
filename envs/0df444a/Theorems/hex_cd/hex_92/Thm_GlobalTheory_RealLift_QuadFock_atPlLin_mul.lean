-- Prove2me | Theorems.hex_cd.hex_92.Thm_GlobalTheory_RealLift_QuadFock_atPlLin_mul
-- name    : GlobalTheory.RealLift.QuadFock.atPlLin_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:12:47.023754+00:00
-- url     : https://prove2.me/theorems/cd928aa4-cd2f-5c66-b38f-bf516f70b76b
-- title:
--   Quad Fock: at Pl Lin mul
-- statement:
--   The Quad Fock construction uses the at Pl Lin mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockToSchwartzIntertwinesMetaplecticQuadratic.lean#L169-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockToSchwartzIntertwinesMetaplecticQuadratic.lean#L169-L172

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_29.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockToSchwartzIntertwinesMetaplecticQuadratic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open MeasureTheory Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.RealWeil
noncomputable section
open GlobalTheory GlobalTheory.RealLift GlobalTheory.RealLift.QuadFock
variable {P Q R S : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.RealLift.QuadFock.atPlLin_mul {V : ι → Type} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℂ (V i)] (w : ι) (L L' : Module.End ℂ (V w)) :
    atPlLin w (L * L') = atPlLin w L * atPlLin w L' := by sorry
