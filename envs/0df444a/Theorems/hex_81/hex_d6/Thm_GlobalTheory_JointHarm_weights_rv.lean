-- Prove2me | Theorems.hex_81.hex_d6.Thm_GlobalTheory_JointHarm_weights_rv
-- name    : GlobalTheory.JointHarm.weights_rv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:13:37.199459+00:00
-- url     : https://prove2.me/theorems/81d65e7c-61b0-5a95-914d-03f9cd6bb8c8
-- title:
--   Joint Harm: weights rv
-- statement:
--   The Joint Harm construction uses the weights rv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AbsSubOfDisjoint.lean#L273-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AbsSubOfDisjoint.lean#L273-L286

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PderivEqZeroOfColOp
import Definitions.hex_87.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColumnDegrees
import Definitions.hex_72.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivationProdPow
import Definitions.hex_fd.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulMinorPoly
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowColWeightsAgree
import Definitions.hex_20.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FnShapeOfJointShape
import Definitions.hex_13.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LengthAddLeOfDisjoint
import Definitions.hex_08.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsSubOfDisjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.JointHarm
variable {p q r s : ℕ}

theorem GlobalTheory.JointHarm.weights_rv {σ : Type} [DecidableEq σ] {m n : ℕ} {z : Fin m × Fin n → σ}
    (hz : Function.Injective z) {P : MvPolynomial σ ℂ} {a : Fin m → ℕ} {a' : Fin n → ℕ}
    (hP : P ≠ 0) (ha : Monotone a) (h1 : ∀ i j : Fin m, i < j → rowOp ℂ z j i P = 0)
    (h2 : ∀ i j : Fin n, i < j → colOp ℂ z j i P = 0) (h3 : ∀ i, rowOp ℂ z i i P = (a i : ℂ) • P)
    (h4 : ∀ i, colOp ℂ z i i P = (a' i : ℂ) • P) :
    ∃ β : ℕ → ℕ, Antitone β ∧ (∀ i, min m n ≤ i → β i = 0) ∧ (∀ i : Fin m, a i = β i.rev) ∧
      ∀ i : Fin n, a' i = β i.rev := by sorry
