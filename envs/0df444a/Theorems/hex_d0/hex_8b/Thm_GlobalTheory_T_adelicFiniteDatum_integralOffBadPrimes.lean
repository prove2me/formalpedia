-- Prove2me | Theorems.hex_d0.hex_8b.Thm_GlobalTheory_T_adelicFiniteDatum_integralOffBadPrimes
-- name    : GlobalTheory.T.adelicFiniteDatum_integralOffBadPrimes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:22:44.767481+00:00
-- url     : https://prove2.me/theorems/d08b29cf-17c3-5291-aa39-34204cc20247
-- title:
--   T: adelic Finite Datum integral Off Bad Primes
-- statement:
--   The T construction uses the adelic Finite Datum integral Off Bad Primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicFiniteDatumIntegralOffBadPrimesStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicFiniteDatumIntegralOffBadPrimesStatement.lean#L6-L7

import Mathlib
import Definitions.hex_63.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicFiniteDatumIntegralOffBadPrimes
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_b4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicFiniteDatumIntegralOffBadPrimesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adelicFiniteDatum_integralOffBadPrimes : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a => PtEx A a → ∀ i hi β β' x x' z, IntOff (t.O u μ).S (xiAd A a i hi β β' x x' z)) := by sorry
