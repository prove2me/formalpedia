-- Prove2me | Theorems.hex_b8.hex_bd.Thm_GlobalTheory_AbhFin_finite_integralClosure_of_formallyUnramified
-- name    : GlobalTheory.AbhFin.finite_integralClosure_of_formallyUnramified
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:15:12.636059+00:00
-- url     : https://prove2.me/theorems/b8bd1c68-ef6f-417f-97e1-8eb99c4ab1b6
-- title:
--   Abh Fin: finite integral Closure of formally Unramified
-- statement:
--   The Abh Fin construction uses the finite integral Closure of formally Unramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteIntegralClosureOfFormallyUnramified.lean#L10-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteIntegralClosureOfFormallyUnramified.lean#L10-L37

import Mathlib
import Definitions.hex_60.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleAdjoinRootXPowSubC
import Definitions.hex_a3.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteIntegralClosureOfFormallyUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.AbhFin

theorem GlobalTheory.AbhFin.finite_integralClosure_of_formallyUnramified (R K C : Type) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing C] [Algebra K C] [Algebra R C] [IsScalarTower R K C] [FiniteDimensional K C]
    [Algebra.FormallyUnramified K C] : Module.Finite R (integralClosure R C) := by sorry
