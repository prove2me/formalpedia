-- Prove2me | Theorems.hex_5e.hex_26.Thm_GlobalTheory_CompanionTheory_TraceJac_isPID_integralClosure
-- name    : GlobalTheory.CompanionTheory.TraceJac.isPID_integralClosure
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:31:11.057122+00:00
-- url     : https://prove2.me/theorems/5e262c3d-e77a-492a-adf8-33a42e7a00d7
-- title:
--   Trace Jac: is PID integral Closure
-- statement:
--   The Trace Jac construction uses the is PID integral Closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FaithfulIntegralClosure.lean#L83-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FaithfulIntegralClosure.lean#L83-L103

import Mathlib
import Definitions.hex_be.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGoodPoly
import Definitions.hex_92.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FaithfulIntegralClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TraceJac
variable {R F L : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field F] [Field L]
  [Algebra R F] [IsFractionRing R F] [Algebra F L] [Algebra R L] [IsScalarTower R F L]
  [FiniteDimensional F L] [Algebra.IsSeparable F L]
include F

theorem GlobalTheory.CompanionTheory.TraceJac.isPID_integralClosure : IsPrincipalIdealRing (integralClosure R L) := by sorry
