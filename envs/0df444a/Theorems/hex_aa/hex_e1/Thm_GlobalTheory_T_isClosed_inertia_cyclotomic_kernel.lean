-- Prove2me | Theorems.hex_aa.hex_e1.Thm_GlobalTheory_T_isClosed_inertia_cyclotomic_kernel
-- name    : GlobalTheory.T.isClosed_inertia_cyclotomic_kernel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T15:39:43.085678+00:00
-- url     : https://prove2.me/theorems/aae1d665-92d2-5d58-b21e-1aaaf22ef576
-- title:
--   T: is Closed inertia cyclotomic kernel
-- statement:
--   The T construction uses the is Closed inertia cyclotomic kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsClosedInertiaCyclotomicKernelStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsClosedInertiaCyclotomicKernelStatement.lean#L8-L9

import Mathlib
import Definitions.hex_0d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsClosedInertiaCyclotomicKernel
import Mathlib
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_36.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ZetaSysUOfHalves
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsClosedInertiaCyclotomicKernelStatement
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ PowerSeries
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isClosed_inertia_cyclotomic_kernel : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [Algebra.IsAlgebraic ℚ Ω] (A : ValuationSubring Ω) (m : ℕ), IsClosed ((Ine (F := ℚ) A ⊓ (cycMod ℚ Ω l m).ker : Subgroup (G ℚ Ω)) : Set (G ℚ Ω)) := by sorry
