-- Prove2me | Theorems.hex_aa.hex_73.Thm_GlobalTheory_RangeOfPowerFixed_mem_range_of_pow_eq_self
-- name    : GlobalTheory.RangeOfPowerFixed.mem_range_of_pow_eq_self
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:00:48.61588+00:00
-- url     : https://prove2.me/theorems/aa73045a-007a-5329-9e78-a44492c92b18
-- title:
--   Range Of Power Fixed: mem range of pow eq self
-- statement:
--   The Range Of Power Fixed construction uses the mem range of pow eq self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRangeOfPowEqSelf.lean#L10-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRangeOfPowEqSelf.lean#L10-L40

import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_bd.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharsOfReading
import Definitions.hex_1c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfPowEqSelf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.RangeOfPowerFixed

theorem GlobalTheory.RangeOfPowerFixed.mem_range_of_pow_eq_self {g : ℕ} [Fact (Nat.Prime g)] {K : Type*} [Field K] [Algebra (ZMod g) K]
    (z : K) (hz : z ^ g = z) : ∃ c : ZMod g, algebraMap (ZMod g) K c = z := by sorry
