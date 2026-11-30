-- Prove2me | Theorems.hex_57.hex_2a.Thm_GlobalTheory_CompanionTheory_TraceJac_finite_frac
-- name    : GlobalTheory.CompanionTheory.TraceJac.finite_frac
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:58:33.416355+00:00
-- url     : https://prove2.me/theorems/572ac75d-d403-4a4b-a9d8-d46f19526981
-- title:
--   Trace Jac: finite frac
-- statement:
--   The Trace Jac construction uses the finite frac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPderivNotDvd.lean#L62-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPderivNotDvd.lean#L62-L102

import Mathlib
import Definitions.hex_92.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FaithfulIntegralClosure
import Definitions.hex_2b.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPderivNotDvd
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

theorem GlobalTheory.CompanionTheory.TraceJac.finite_frac {A B F L : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra A B] [Module.Finite A B] [Field F] [Field L] [Algebra A F] [IsFractionRing A F]
    [Algebra B L] [IsFractionRing B L] [Algebra F L] [Algebra A L] [IsScalarTower A F L]
    [IsScalarTower A B L] : FiniteDimensional F L := by sorry
