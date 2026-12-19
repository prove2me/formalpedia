-- Prove2me | Theorems.hex_7e.hex_aa.Thm_UpperTheory_trace_restrict_eq_of_hasFinTrace
-- name    : UpperTheory.trace_restrict_eq_of_hasFinTrace
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T02:21:05.108668+00:00
-- url     : https://prove2.me/theorems/7eaa169e-984e-5fd4-8c4a-226fa4d25984
-- title:
--   Upper Theory: trace restrict eq of has Fin Trace
-- statement:
--   The Upper Theory construction uses the trace restrict eq of has Fin Trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/TraceRestrictEqOfHasFinTrace.lean#L5-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/TraceRestrictEqOfHasFinTrace.lean#L5-L23

import Definitions.hex_b6.hex_5a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_LocUApply
import Definitions.hex_8d.hex_38.Def_Development_AutomorphicArithmetic_TwistedTraces_TraceRestrictEqOfHasFinTrace
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.CuspidalSpectrum GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.PRep Formalism.BasicNotions GlobalTheory.CuspRep GlobalTheory.SmGL UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.C.Sf

theorem UpperTheory.trace_restrict_eq_of_hasFinTrace :
    ∀ (S : Type) [AddCommGroup S] [Module ℂ S] (Q Q' : Submodule ℂ S) [FiniteDimensional ℂ Q'] (g : S →ₗ[ℂ] S) (t : ℂ) (m : Module.End ℂ Q') (e : Q' →ₗ[ℂ] S), Q ≤ Q' → HasFinTrace g t → (∀ x, g x ∈ Q) → (∀ x : Q', ((m x : Q') : S) = g (e x)) → (∀ x : Q', (x : S) ∈ Q → e x = x) → LinearMap.trace ℂ Q' m = t := by sorry
