-- Prove2me | Theorems.hex_5e.hex_27.Thm_UpperTheory_ConvolutionTheory_C_Sf_mem_fixU
-- name    : UpperTheory.ConvolutionTheory.C.Sf.mem_fixU
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:34:57.167096+00:00
-- url     : https://prove2.me/theorems/5e27bc3e-84c9-58ca-8841-2ae6f486bd27
-- title:
--   Sf: mem fix U
-- statement:
--   The Sf construction uses the mem fix U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PowerSumTraces/SfDefs.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PowerSumTraces/SfDefs.lean#L21-L21

import Mathlib
import Definitions.hex_0f.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_CuspidalMultiplicityOneTotallyComplex
import Definitions.hex_1b.hex_88.Def_GroundTheory_AutomorphicForms_SmoothRep
import Definitions.hex_5b.hex_04.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_SfDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.Automorphic
open scoped InnerProductSpace
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.C.Sf
variable {G : Type} [Group G] [TopologicalSpace G] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {S : Type} [AddCommGroup S] [Module ℂ S]

theorem UpperTheory.ConvolutionTheory.C.Sf.mem_fixU {π : UnitaryRep G H} {U : Subgroup G} {v : H} : v ∈ fixU π U ↔ ∀ u ∈ U, π u v = v := by sorry
