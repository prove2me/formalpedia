-- Prove2me | Theorems.hex_4e.hex_e2.Thm_GlobalTheory_Harm_inv_mem_unitaryGroup
-- name    : GlobalTheory.Harm.inv_mem_unitaryGroup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:02:37.948182+00:00
-- url     : https://prove2.me/theorems/4ee22085-b700-4123-a87b-2ac8febb7260
-- title:
--   Harm: inv mem unitary Group
-- statement:
--   The Harm construction uses the inv mem unitary Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarmonicColumnOperatorEndMemOfUnitaryStable.lean#L322-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarmonicColumnOperatorEndMemOfUnitaryStable.lean#L322-L326

import Mathlib
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_01.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarmonicColumnOperatorEndMemOfUnitaryStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {T : Type*} [DecidableEq T] {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem GlobalTheory.Harm.inv_mem_unitaryGroup (g : GL κ ℂ) (hg : (g : Matrix κ κ ℂ) ∈ unitaryGroup κ ℂ) :
    ((g⁻¹ : GL κ ℂ) : Matrix κ κ ℂ) ∈ unitaryGroup κ ℂ := by sorry
