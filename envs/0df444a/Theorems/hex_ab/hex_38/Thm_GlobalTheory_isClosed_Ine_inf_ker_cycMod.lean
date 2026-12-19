-- Prove2me | Theorems.hex_ab.hex_38.Thm_GlobalTheory_isClosed_Ine_inf_ker_cycMod
-- name    : GlobalTheory.isClosed_Ine_inf_ker_cycMod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T15:01:53.407272+00:00
-- url     : https://prove2.me/theorems/ab3806b6-f879-515a-8e13-f3a3a772fd50
-- title:
--   Global Theory: is Closed Ine inf ker cyc Mod
-- statement:
--   The Global Theory construction uses the is Closed Ine inf ker cyc Mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsClosedInertiaCyclotomicKernel.lean#L89-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsClosedInertiaCyclotomicKernel.lean#L89-L94

import Mathlib
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_36.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ZetaSysUOfHalves
import Definitions.hex_36.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousToZModPow
import Definitions.hex_0d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsClosedInertiaCyclotomicKernel
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ PowerSeries
open GlobalTheory.InertiaClosed

theorem GlobalTheory.isClosed_Ine_inf_ker_cycMod : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω]
    [Algebra.IsAlgebraic ℚ Ω] (A : ValuationSubring Ω) (m : ℕ),
    IsClosed ((Ine (F := ℚ) A ⊓ (cycMod ℚ Ω l m).ker : Subgroup (G ℚ Ω)) : Set (G ℚ Ω)) := by sorry
