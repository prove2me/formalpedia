-- Prove2me | Theorems.hex_ac.hex_22.Thm_GlobalTheory_EisM_not_dvd_of_prime_of_eq_neg_one
-- name    : GlobalTheory.EisM.not_dvd_of_prime_of_eq_neg_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:48:32.158127+00:00
-- url     : https://prove2.me/theorems/ac22d74b-ed0b-52af-a807-0f4792efd926
-- title:
--   Eis M: not dvd of prime of eq neg one
-- statement:
--   The Eis M construction uses the not dvd of prime of eq neg one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LseriesNeZeroReGeOneOfPositivity.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LseriesNeZeroReGeOneOfPositivity.lean#L12-L19

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_f9.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlobalPositivityIneqMultiplicativeCoeffStatement
import Definitions.hex_35.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NotSummableInvPrimesCongrNegOneStatement
import Definitions.hex_79.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LseriesNeZeroReGeOneOfPositivity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
open GlobalTheory GlobalTheory.EisM

theorem GlobalTheory.EisM.not_dvd_of_prime_of_eq_neg_one {M p : ℕ} (hp : p.Prime) (h : (p : ZMod M) = -1) :
    ¬ p ∣ M := by sorry
