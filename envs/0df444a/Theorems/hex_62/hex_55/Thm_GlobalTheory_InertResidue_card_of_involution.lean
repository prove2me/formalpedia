-- Prove2me | Theorems.hex_62.hex_55.Thm_GlobalTheory_InertResidue_card_of_involution
-- name    : GlobalTheory.InertResidue.card_of_involution
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:08:31.009377+00:00
-- url     : https://prove2.me/theorems/62558a5f-3caf-5319-bb4d-d67dff47fe05
-- title:
--   Inert Residue: card of involution
-- statement:
--   The Inert Residue construction uses the card of involution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AbsNormCmPrimeInertPrimeSign.lean#L13-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AbsNormCmPrimeInertPrimeSign.lean#L13-L58

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdxEqRelIndex
import Definitions.hex_08.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Hilbert90IntegralIdelesOfMovedPrimes
import Definitions.hex_36.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormCmPrimeInertPrimeSign
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.RatEqui GlobalTheory.InertParity
open scoped BigOperators Pointwise
open GlobalTheory GlobalTheory.InertResidue

theorem GlobalTheory.InertResidue.card_of_involution {k : Type} [Field k] [Finite k] {q : ℕ} [Fact q.Prime] [CharP k q] (s : k →+* k)
    (hs : ∀ x, s (s x) = x) {r : k} {m : ℤ} (hr : r ^ 2 = m) (hsr : s r = -r) (hne : -r ≠ r) :
    (∃ f, Odd f ∧ Nat.card k = q ^ (2 * f)) ∧ ¬ IsSquare (m : ZMod q) := by sorry
