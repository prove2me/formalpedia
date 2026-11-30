-- Prove2me | Theorems.hex_d2.hex_2f.Thm_GlobalTheory_T_theta_distribution_nonzero_admissible
-- name    : GlobalTheory.T.theta_distribution_nonzero_admissible
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:15:52.029647+00:00
-- url     : https://prove2.me/theorems/d22f4f1a-986e-52f9-b2a3-46e7fd31a975
-- title:
--   T: theta distribution nonzero admissible
-- statement:
--   The T construction uses the theta distribution nonzero admissible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/ThetaSumAdmissibilityStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/ThetaSumAdmissibilityStatement.lean#L7-L8

import Mathlib
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_a8.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibilityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.theta_distribution_nonzero_admissible : ∀ (F : Type) [Field F] [NumberField F] [LocallyCompactSpace (AdeleRing (𝓞 F) F)] [Invertible (2 : AdeleRing (𝓞 F) F)] (κ : Type) [Fintype κ], (∀ Φ ∈ schA F κ, Summable fun x : κ → F => ‖Φ (fun i => algebraMap F (AdeleRing (𝓞 F) F) (x i))‖) ∧ (∃ l ∈ (adeleClass F).adm κ, ∀ Φ ∈ schA F κ, l Φ = thetaSum F Φ) ∧ ∃ Φ ∈ schA F κ, thetaSum F Φ ≠ 0 := by sorry
