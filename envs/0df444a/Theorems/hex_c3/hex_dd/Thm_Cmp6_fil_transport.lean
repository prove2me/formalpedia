-- Prove2me | Theorems.hex_c3.hex_dd.Thm_Cmp6_fil_transport
-- name    : Cmp6.fil_transport
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:02:48.044019+00:00
-- url     : https://prove2.me/theorems/c3ddfdc5-4440-5317-84b6-e4b0ad1b39c0
-- title:
--   Cmp6: fil transport
-- statement:
--   The Cmp6 construction uses the fil transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/ThetaKernelDeRham/KerThetaEqSpanSymmTBdR.lean#L29-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/ThetaKernelDeRham/KerThetaEqSpanSymmTBdR.lean#L29-L42

import Mathlib
import Definitions.hex_01.hex_d2.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_GammaEqDpow
import Definitions.hex_45.hex_58.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRham
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_1d.hex_26.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_ThetaKernelDeRham_KerThetaEqSpanSymmTBdR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge
open Cmp6
variable (l : ℕ) [Fact l.Prime]

theorem Cmp6.fil_transport {A B K L : Type} [CommRing A] [CommRing B] [Field K] [Field L] [Algebra A K]
    [Algebra B L] (f : A ≃+* B) (F : K ≃+* L) (h : ∀ y, F (algebraMap A K y) = algebraMap B L (f y))
    (t : B) (a : ℤ) (x : K) :
    x ∈ Submodule.span A {algebraMap A K (f.symm t) ^ a} ↔
      F x ∈ Submodule.span B {algebraMap B L t ^ a} := by sorry
