-- Prove2me | Theorems.hex_9f.hex_37.Thm_GlobalTheory_UnipVol_index_eq_prime_pow
-- name    : GlobalTheory.UnipVol.index_eq_prime_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:06:04.882273+00:00
-- url     : https://prove2.me/theorems/9f37e4eb-7703-526a-a3d7-471199f017a8
-- title:
--   Unip Vol: index eq prime pow
-- statement:
--   The Unip Vol construction uses the index eq prime pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnipotentLevelNilpotent.lean#L13-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnipotentLevelNilpotent.lean#L13-L42

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_8b.hex_f6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepDataRec
import Definitions.hex_e8.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCastMemOfPrimeDvdAbsNorm
import Definitions.hex_84.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnipotentLevelNilpotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.DIV Classical
open GlobalTheory GlobalTheory.UnipVol

theorem GlobalTheory.UnipVol.index_eq_prime_pow {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex] {p : ℕ} (hp : p.Prime)
    (hroot : ∀ (g : G) (m : ℕ), m.Coprime p → g ^ m ∈ H → g ∈ H) : ∃ k, H.index = p ^ k := by sorry
