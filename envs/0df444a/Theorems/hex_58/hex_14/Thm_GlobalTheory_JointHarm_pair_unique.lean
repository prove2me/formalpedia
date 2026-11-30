-- Prove2me | Theorems.hex_58.hex_14.Thm_GlobalTheory_JointHarm_pair_unique
-- name    : GlobalTheory.JointHarm.pair_unique
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:13:39.535239+00:00
-- url     : https://prove2.me/theorems/5814012c-036c-5c9a-92e5-c92e21b71388
-- title:
--   Joint Harm: pair unique
-- statement:
--   The Joint Harm construction uses the pair unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AbsSubOfDisjoint.lean#L247-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AbsSubOfDisjoint.lean#L247-L260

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

theorem GlobalTheory.JointHarm.pair_unique {n : ℕ} {α β α' β' : ℕ → ℕ} (h1 : ∀ i, n ≤ i → α i = 0)
    (h2 : ∀ i, n ≤ i → β i = 0) (h1' : ∀ i, n ≤ i → α' i = 0) (h2' : ∀ i, n ≤ i → β' i = 0)
    (h : ∀ i : Fin n, α i = 0 ∨ β i.rev = 0) (h' : ∀ i : Fin n, α' i = 0 ∨ β' i.rev = 0)
    (e : ∀ i : Fin n, (α i : ℚ) - β i.rev = α' i - β' i.rev) : α = α' ∧ β = β' := by sorry
