-- Prove2me | Theorems.hex_98.hex_07.Thm_GlobalTheory_FockHeisQuad_fockAct2_expand
-- name    : GlobalTheory.FockHeisQuad.fockAct2_expand
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:59:10.751488+00:00
-- url     : https://prove2.me/theorems/9807f722-b5d4-5b10-8a26-a0bcc9922544
-- title:
--   Fock Heis Quad: fock Act2 expand
-- statement:
--   The Fock Heis Quad construction uses the fock Act2 expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockAct2EqSymmetrisedHeisenbergQuadratic.lean#L80-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockAct2EqSymmetrisedHeisenbergQuadratic.lean#L80-L87

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_1c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirFockAct1SubCasimirFockAct2
import Definitions.hex_b5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockAct2EqSymmetrisedHeisenbergQuadratic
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
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.FockHeisQuad
variable {P Q R S : ℕ}

theorem GlobalTheory.FockHeisQuad.fockAct2_expand (Y : Mat R S) :
    fockAct2 P Q R S Y = ∑ a : Ix P Q, ∑ b : Ix R S, ∑ b' : Ix R S, Y b' b • omE (a, b') (a, b) := by sorry
