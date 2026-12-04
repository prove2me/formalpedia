-- Prove2me | Theorems.hex_85.hex_e1.Thm_GlobalTheory_FockHeisQuad_upq_entry
-- name    : GlobalTheory.FockHeisQuad.upq_entry
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:49:21.044031+00:00
-- url     : https://prove2.me/theorems/85e1dbfd-b340-5eab-ba81-bfc839f076b2
-- title:
--   Fock Heis Quad: upq entry
-- statement:
--   The Fock Heis Quad construction uses the upq entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockAct2EqSymmetrisedHeisenbergQuadratic.lean#L61-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockAct2EqSymmetrisedHeisenbergQuadratic.lean#L61-L72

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
open GlobalTheory GlobalTheory.FockHeisQuad
variable {R S : ℕ}

theorem GlobalTheory.FockHeisQuad.upq_entry (Y : Mat R S) (hY : Y ∈ upq R S) {P Q : ℕ} (a : Ix P Q) (b b' : Ix R S) :
    lineSign a b * (lineSign a b' * star (Y b' b)) = - Y b b' := by sorry
