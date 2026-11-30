-- Prove2me | Theorems.hex_8c.hex_4b.Thm_UpperTheory_InertGen_mem_inertG_iff
-- name    : UpperTheory.InertGen.mem_inertG_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:23:07.322808+00:00
-- url     : https://prove2.me/theorems/8c4bb95a-5b18-4b30-8a70-4ea843d43b11
-- title:
--   Inert Gen: mem inert G iff
-- statement:
--   The Inert Gen construction uses the mem inert G iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/InertGen.lean#L20-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/InertGen.lean#L20-L43

import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_e6.hex_f6.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_CycBasic
import Definitions.hex_c1.hex_62.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_InertGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField
noncomputable section
open UpperTheory UpperTheory.InertGen
open Formalism.HC Formalism.FrobeniusOrbits Formalism.BasicNotions
variable {φ : Frame} (H : HostRaw φ)

theorem UpperTheory.InertGen.mem_inertG_iff (l : ℕ) (σ : H.E ≃ₐ[ℚ] H.E) : σ ∈ inertG H l ↔
    ∃ u : (ZMod H.condN)ˣ, (u : ZMod H.condN).val ≡ 1 [MOD ordCompl[l] H.condN] ∧ H.gal σ = H.art u := by sorry
